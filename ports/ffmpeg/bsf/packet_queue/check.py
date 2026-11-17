"""Run the public BSF queue client on stock and checked FFmpeg builds."""
import argparse
from collections import Counter
import json
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path.insert(0, str(PORT))
from avutil.local_exports import archive_exports

ROOTS = ("bsf_queue_send", "bsf_queue_receive")


def client(build, binary, cc, provider=None):
    config = dict(row.split("=", 1) for row in (build / "ffbuild/config.mak").read_text().splitlines()
                  if "=" in row)
    flags = shlex.split(config["EXTRALIBS-avcodec"] + " " + config["EXTRALIBS-avutil"])
    if provider:
        # Explicit ordering lets a checked-source control replace the provider.
        flags = [flag for flag in flags if flag != "-lvive_bsf_queue"]
        flags = [str(provider), "-L" + str(provider.parent), *flags]
    subprocess.run([cc, "-std=c17", "-I", build, "-I", build / "src", HERE / "client.c",
                    build / "libavcodec/libavcodec.a", build / "libavutil/libavutil.a",
                    *flags, "-o", binary], check=True)


def changed_precedence(work, core, cc):
    # An occupied slot wins over EOF in both changed branches.
    module = work / "queue.vive"
    source = (HERE / module.name).read_text()
    edits = (("  if ended return 2\n  if occupied return 0",
              "  if occupied return 0\n  if ended return 2"),
             ("  if ended\n    late_packet job ?\n    return 3\n  if occupied return 1",
              "  if occupied return 1\n  if ended\n    late_packet job ?\n    return 3"))
    for old, new in edits:
        assert source.count(old) == 1
        source = source.replace(old, new)
    module.write_text(source)
    header = "vive_bsf_queue.h"
    shutil.copyfile(HERE / header, work / header)
    return archive_exports(work, core / ".lake/build/bin/nativeC", core / "runtime", cc, header,
                           "changed-queue.a", [(module, ROOTS, (module,))])


def execute(binary, *args):
    result = subprocess.run([binary, *args], capture_output=True, text=True)
    if result.returncode:
        raise RuntimeError(f"{binary}: exit {result.returncode}\n{result.stderr}")
    return result.stdout.splitlines()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "library", "work"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--core", type=Path, default=PORT.parents[1] / "core")
    parser.add_argument("--cc", default="cc")
    args = parser.parse_args()
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    traces = {}
    imports = {}
    for mode, build in (("stock", args.stock.resolve()), ("vive", args.vive.resolve())):
        binary = work / (mode + "-client")
        client(build, binary, args.cc, args.library.resolve() if mode == "vive" else None)
        traces[mode] = execute(binary)
        (work / (mode + ".tsv")).write_text("\n".join(traces[mode]) + "\n")
        symbols = subprocess.check_output(["nm", "-u", build / "libavcodec/bsf.o"], text=True)
        imports[mode] = sorted({line.split()[-1].lstrip("_") for line in symbols.splitlines()
                                if "vive_bsf_queue_" in line})
        assert imports[mode] == (sorted("vive_" + root for root in ROOTS) if mode == "vive" else [])
        assert execute(binary, "pending-first") == [name + "\tEINVAL\tEOF" for name in ("null", "text2movsub")]
    assert traces["stock"] == traces["vive"]
    with TemporaryDirectory(dir=work) as directory:
        stage = Path(directory)
        modified = changed_precedence(stage, args.core.resolve(), args.cc)
        binary = stage / "client"
        client(args.vive.resolve(), binary, args.cc, modified)
        control = execute(binary, "pending-first")
        assert control == [name + "\tEAGAIN\tOK" for name in ("null", "text2movsub")], control
    calls = Counter(line.split("\t")[0] for line in traces["vive"])
    print(json.dumps(dict(operations_per_build=dict(calls), queue_imports=imports, pending_first=control), indent=2))


if __name__ == "__main__":
    main()
