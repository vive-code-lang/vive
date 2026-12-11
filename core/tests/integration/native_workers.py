"""Build checked C exports for native test callers."""
import ctypes
from pathlib import Path
import subprocess
import tempfile


def load_workers(core, cc, work, source, *, names=None, prefix="vive_", flags=("-std=c11", "-O2"), bin_dir=None):
    # dlopen reuses a handle when two exports use the same library path.
    directory = Path(tempfile.mkdtemp(dir=work))
    compiler = (bin_dir or core / ".lake/build/bin") / "nativeC"
    entries = (["--public-prefix", prefix] if names is None else
               [arg for name in names for arg in (name, prefix + name)])
    subprocess.run([compiler, "export-many", source, directory, *entries], check=True)
    library = directory / "workers.so"
    subprocess.run([cc, *flags, "-shared", "-fPIC", "-I", core / "runtime",
                    *sorted(directory.glob("*.c")), "-o", library], check=True)
    return ctypes.CDLL(str(library))
