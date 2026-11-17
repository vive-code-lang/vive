"""Feed media over stdin and collect the program's complete output."""
import subprocess
import tempfile


def run_output(command, data=None, *, stderr=None):
    # On Darwin a blocking pipe write can wait for its whole input buffer.
    # Spill stdout so the child can keep reading while the parent supplies stdin.
    with tempfile.TemporaryFile() as result:
        subprocess.run(command, input=data, stdout=result, stderr=stderr, check=True)
        result.seek(0)
        return result.read()
