"""Stop a program of the engine in order.

Ctrl-C, `kill` and a closed terminal all raise KeyboardInterrupt, so that every program that this one started ends and
no temporary folder stays. Lake and leanc start others, so each of them gets a group of processes of its own.
"""
import os
import signal
import subprocess

SIGNALS = signal.SIGINT, signal.SIGTERM, signal.SIGHUP


def ready():
    """The first signal counts. Another one, as from npm/hence.cjs after a Ctrl-C that this program has got itself, would only
    disturb the tidying up. What the caller has switched off stays off, as with nohup."""
    def stop(*_):
        for x in SIGNALS:
            signal.signal(x, signal.SIG_IGN)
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


def output(command, seen=None, **options):
    """Like subprocess.run with the output as text, but if this program is stopped, the whole group ends. SEEN is a set that has
    the program while it runs."""
    run = subprocess.Popen(command, text=True, errors="replace", stdout=subprocess.PIPE, stderr=subprocess.PIPE, start_new_session=True, **options)
    if seen is not None:
        seen.add(run)
    try:
        out, err = run.communicate()
    except BaseException:
        end(run)
        raise
    finally:
        if seen is not None:
            seen.discard(run)
    return subprocess.CompletedProcess(command, run.returncode, out, err)
