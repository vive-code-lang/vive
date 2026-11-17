"""Compile the port with the standard library belonging to the selected runtime."""
from contextlib import contextmanager
from pathlib import Path
from shutil import copyfile
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent

@contextmanager
def checked_sources(runtime, out):
    # Imports in the production source stay repository-relative. Materialize
    # this small port beside the selected Core snapshot, so an independent
    # change in the live core/std does not silently change a pinned build.
    with TemporaryDirectory(dir=out) as scratch:
        tree = Path(scratch)
        port = tree / "ports/ffmpeg/h264_entropy"
        port.mkdir(parents=True)
        (tree / "core").mkdir()
        (tree / "core/std").symlink_to(runtime.resolve().parent / "std", target_is_directory=True)
        for source in HERE.glob("*.vive"):
            copyfile(source, port / source.name)
        shared = port.parent / "bsf"
        shared.mkdir()
        copyfile(HERE.parent / "bsf/padded_bits.vive", shared / "padded_bits.vive")
        yield port
