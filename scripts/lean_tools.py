"""Select Lean for nested commands while keeping the host C compiler and linker."""
from contextlib import contextmanager
import os
from pathlib import Path
import shutil
import tempfile


@contextmanager
def lean_tools(lake):
    lake = Path(shutil.which(str(lake)) or lake).absolute()
    with tempfile.TemporaryDirectory(prefix='vive-lean-') as directory:
        tools = Path(directory)
        (tools / 'lake').symlink_to(lake)
        lean = lake.with_name('lean')
        if lean.is_file():
            (tools / 'lean').symlink_to(lean)
        yield lake, {**os.environ, 'PATH': directory + os.pathsep + os.environ['PATH']}
