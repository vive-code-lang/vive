"""Link original BGMC beside the registered Surface replacement and compare decoder state after every block."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
CORE = PORT.parents[1] / "core"
sys.path.insert(0, str(PORT))
from upstream.packages.als_bgmc import package
from upstream.registered_client import compile_recipe, link_client, overlay, registered_object


def check(stock, native, work):
    rel = Path(package.caller + ".c")
    src = overlay(stock, work, package)
    link = work / "link"
    lib = package.library(link, native, compile_recipe(stock, rel)[0], CORE / "runtime")
    alloc = ["-Dav_malloc=bgmc_test_malloc", "-Dav_freep=bgmc_test_freep"]
    old = registered_object(stock, rel, stock / "src" / rel, work / "bgmc-stock.o", *alloc,
                            "-Dff_bgmc_init=oracle_init", "-Dff_bgmc_end=oracle_close",
                            "-Dff_bgmc_decode_init=oracle_start", "-Dff_bgmc_decode=oracle_decode",
                            "-Dff_bgmc_decode_end=oracle_end")
    new = registered_object(stock, rel, src, work / "bgmc-surface.o", *alloc, "-I" + str(link),
                            "-DCONFIG_LIBVIVE_ALS_BGMC=1")
    client = work / "api.c"
    client.write_text('#include "' + str(link / "bgmc_exports.h") + '"\n#include "' + str(HERE / "oracle.c") + '"\n')
    probe = link_client(stock, client, work / "oracle", ["-DHAVE_AV_CONFIG_H", "-I" + str(link), old, new], [lib])
    run = subprocess.run([probe], capture_output=True, text=True)
    if run.returncode:
        raise RuntimeError((run.returncode, run.stderr[-1800:]))
    return json.loads(run.stdout)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock",type=Path)
    parser.add_argument("--native",type=Path,default=CORE / ".lake/build/bin/nativeC")
    parser.add_argument("--report",type=Path)
    args=parser.parse_args()
    with tempfile.TemporaryDirectory() as t:
        totals=check(args.stock.resolve(),args.native.resolve(),Path(t))
        print(json.dumps(totals))
        if args.report:
            args.report.write_text(json.dumps(totals,indent=2)+"\n")
