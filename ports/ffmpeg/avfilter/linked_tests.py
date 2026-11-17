"""Link filter API tests with the host libraries selected by a configured FFmpeg build."""
from pathlib import Path
import subprocess
import tempfile

from upstream.api_client import build_test_client


def linked_tests(build: Path, directory: Path, sources):
    for source in sources:
        yield build_test_client(build, source, directory / source.stem)


def compare_linked_output(stock: Path, candidate: Path, source: Path, size: int):
    results = []
    with tempfile.TemporaryDirectory() as scratch:
        for exe in (stock, candidate):
            test, = linked_tests(exe.resolve().parent, Path(scratch), [source.resolve()])
            results.append(subprocess.check_output([test]))
    if len(results[0]) != size or results[0] != results[1]:
        mismatch = next((i for i, (a, b) in enumerate(zip(*results)) if a != b), None)
        raise ValueError(f"{source.name}: expected {size} matching bytes, "
                         f"got {len(results[0])}/{len(results[1])}, first difference {mismatch}")
