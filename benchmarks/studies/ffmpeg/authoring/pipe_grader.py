"""Run a historical grader with concurrent stdin feeding and output collection on Darwin."""
from pathlib import Path
import runpy
import subprocess
import sys
from threading import Thread


communicate = subprocess.Popen.communicate


def communicate_media(process, input=None, timeout=None):
    if not input or process.stdin is None or not (process.stdout or process.stderr):
        return communicate(process, input, timeout)
    # The Darwin selector sometimes reports writable space just before a
    # blocking pipe write. A diagnostic child can fill stderr while Python
    # fills stdin. Preserve the real pipes and drain them concurrently.
    writer, process.stdin = process.stdin, None
    errors = []
    def feed():
        try:
            with writer:
                writer.write(input)
        except BrokenPipeError:
            pass  # communicate permits children to stop reading on an error.
        except OSError as error:
            errors.append(error)

    feeder = Thread(target=feed, daemon=True)
    feeder.start()
    # On timeout subprocess.run kills the child, which releases its stdin.
    # Joining before the caller can kill it would defeat the original timeout.
    output = communicate(process, timeout=timeout)
    feeder.join()
    if errors:
        raise errors[0]
    return output


if __name__ == "__main__":
    subprocess.Popen.communicate = communicate_media
    script = Path(sys.argv.pop(1))
    sys.argv[0] = str(script)
    sys.path.insert(0, str(script.parent))
    runpy.run_path(str(script), run_name="__main__")
