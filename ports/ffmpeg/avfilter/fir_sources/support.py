"""Install the FIR stream boundary and link the windows' scalar libm calls."""
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent


def install_headers(out):
    out.mkdir(exist_ok=True, parents=True)
    for name in ("vive_fir_stream.h", "vive_fir_adapter.h", "windows_io.h"):
        shutil.copyfile(HERE / name, out / name)
    shutil.copyfile(HERE.parents[1] / "avutil/bessel/bessel_vive.h", out / "bessel_vive.h")


def add_window_math(archive, cc, flags=()):
    obj = archive.parent / "fir_window_math.o"
    subprocess.run([cc, "-std=c11", "-O3", "-fPIC", "-fno-math-errno", *flags,
                    "-c", HERE / "window_math.c", "-o", obj], check=True)
    subprocess.run(["ar", "rs", archive, obj], check=True)
    return archive
