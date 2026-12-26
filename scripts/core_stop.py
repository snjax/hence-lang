"""Stop a program of the engine in order.

Ctrl-C, `kill` and a closed terminal all raise KeyboardInterrupt, so that every program that this one started ends and
no temporary folder stays. Lake and leanc start others, so each of them gets a group of processes of its own.
"""
import os
import signal
import subprocess
import threading
import time

SIGNALS = signal.SIGINT, signal.SIGTERM, signal.SIGHUP
stopped = False     # a signal has come
late = False        # a program has reached its limit in time
starting = False    # the main thread is starting a program and does not know its number yet


class Late(Exception):
    """A program had to end before it was done, because its time was over."""


def ready():
    """The first signal counts. Another one, as from npm/hence.cjs after a Ctrl-C that this program has got itself, would only
    disturb the tidying up. What the caller has switched off stays off, as with nohup."""
    def stop(*_):
        global stopped
        stopped = True
        for x in SIGNALS:
            signal.signal(x, signal.SIG_IGN)
        if not starting:
            raise KeyboardInterrupt
    for x in SIGNALS:
        if signal.getsignal(x) != signal.SIG_IGN:
            signal.signal(x, stop)


def end(run):
    """Ends a program that `start` has started, with all that belongs to it."""
    try:
        os.killpg(run.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass    # it has just ended by itself
    run.wait()


def output(command, seen=None, until=None, **options):
    """Like subprocess.run with the output as text, but if this program is stopped, the whole group ends. SEEN is a set that has
    the program while it runs. If it still runs at the time UNTIL of time.monotonic(), the group ends too, and this raises Late."""
    global starting, late
    if until is not None and time.monotonic() >= until:
        late = True
        raise Late
    main, run = threading.current_thread() is threading.main_thread(), None
    try:
        # An exception inside of Popen would lose a program that runs already. So a signal waits until its number is known.
        starting = main or starting
        try:
            run = subprocess.Popen(command, text=True, errors="replace", stdout=subprocess.PIPE, stderr=subprocess.PIPE, start_new_session=True, **options)
        finally:
            starting = starting and not main
        if seen is not None:
            seen.add(run)
        if stopped:
            raise KeyboardInterrupt
        out, err = run.communicate(timeout=None if until is None else max(0, until - time.monotonic()))
    except subprocess.TimeoutExpired:
        late = True
        end(run)
        raise Late from None
    except BaseException:
        if run:
            end(run)
        raise
    finally:
        if seen is not None:
            seen.discard(run)
    return subprocess.CompletedProcess(command, run.returncode, out, err)
