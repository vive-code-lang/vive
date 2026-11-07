"""Replay recorded schedules without coupling the producer's and consumer's pipes."""
import subprocess


def schedule(path, rows):
    with path.open("w") as stream:
        for row in rows:
            print(*row, file=stream)
    return path


def replay(command, inputs, results):
    with inputs.open("rb") as source, results.open("wb") as output:
        subprocess.run(command, stdin=source, stdout=output, check=True)
    return results
