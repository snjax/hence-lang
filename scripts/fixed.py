"""Command-line entry point for the fixed-supply ERC20 compiler."""
import subprocess

from fixed_supply import main


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        raise SystemExit(str(error)) from error
