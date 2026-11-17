"""Compare the public priority queue and VVC executor, including partial worker construction."""
import argparse
import difflib
import os
from pathlib import Path
import shlex
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
HOOKS = {"av_mallocz":"ve_mallocz", "av_calloc":"ve_calloc", "pthread_mutex_init":"ve_mutex_init",
         "pthread_mutex_destroy":"ve_mutex_destroy", "pthread_cond_init":"ve_cond_init",
         "pthread_cond_destroy":"ve_cond_destroy", "pthread_create":"ve_create", "pthread_join":"ve_join"}


def observe(build, stage):
    cc = [os.environ.get("CC", "cc"), "-std=c17", "-O2", "-DHAVE_AV_CONFIG_H", "-I", build,
          "-I", (build/"src").resolve(), "-I", build.parent/"link"]
    cfg = (build/"ffbuild/config.mak").read_text().splitlines()
    deps = [f for line in cfg if line.startswith(("EXTRALIBS-avcodec=", "EXTRALIBS-avutil="))
            for f in shlex.split(line.split("=",1)[1])]
    libs = [build/"libavcodec/libavcodec.a", build/"libavutil/libavutil.a", "-L", build.parent/"link", *deps]
    drivers = {"queue": [HERE/"check.c"]}
    if "#define HAVE_THREADS 1" in (build/"config.h").read_text():
        objects = []
        for lib in ("libavutil", "libavcodec"):
            obj = stage / (lib + ".o")
            subprocess.run([*cc, *(f"-D{x}={y}" for x,y in HOOKS.items()), "-c",
                            build/"src"/lib/"executor.c", "-o", obj], check=True)
            objects.append(obj)
        drivers["factory"] = [HERE/"factory_check.c", *objects]
    rows = {}
    for name, sources in drivers.items():
        exe = stage / name
        subprocess.run([*cc, *sources, *libs, "-o", exe], check=True)
        rows[name] = subprocess.check_output([exe], text=True).splitlines()
    return rows


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("vive", type=Path)
    a = p.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        stage = Path(tmp)
        expected, found = (observe(build.resolve(),stage) for build in (a.stock,a.vive))
        for name, rows in expected.items():
            if rows != found[name]:
                raise ValueError("\n".join(difflib.unified_diff(rows,found[name],"stock","Surface")))
            print(f"{len(rows)} {name} observations matched")
