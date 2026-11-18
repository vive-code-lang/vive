"""Compare CABAC state, decoded motion and public frames on the same VVC streams."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import shlex
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
CASES = ("vvc-conformance/IBC_B_Tencent_2.bit", "vvc-conformance/ACT_A_3.bit",
         "vvc-conformance/SCALING_A_1.bit", "vvc-conformance/RPR_A_4.bit",
         "vvc/mv-clip-wrap.vvc", "vvc/rpr-weighted-pred.vvc")
NAMES = {14: "merge", 15: "subblock", 16: "gpm", 17: "ciip", 18: "mmvd", 19: "smvd",
         20: "affine", 21: "bdof", 22: "dmvr"}


def traced_ffmpeg(target, directory):
    directory.mkdir()
    native = (target / "src/libavcodec/vvc/ctu.c").read_text()
    signature = "static int inter_data(VVCLocalContext *lc)\n{"
    start = native.index(signature)
    end = native.index("\n}", start) + 2
    body = native[start:end].replace("static int inter_data(", "static int vci_unobserved(", 1)
    native = native[:start] + body + '\n#include "trace.h"\n' + native[end:]
    # Observe the definition even if the coding-tree caller lives in an adapter.
    binding = "#include <vvc_ctu_inter_adapter.h>"
    native = native.replace(binding, '#define inter_data vci_unobserved\n' + binding +
                            '\n#undef inter_data\n#include "trace.h"')
    source = directory / "ctu.c"
    source.write_text(native)
    obj = directory / "ctu.o"
    subprocess.run(["make", "-f", "Makefile", "-f", HERE / "trace.mk", "vvc-ctu-trace-object",
                    f"VCI_HEADERS={HERE}", f"VCI_SOURCE={source}", f"VCI_OBJECT={obj}"],
                   cwd=target, check=True)
    lines = subprocess.check_output(["make", "-n", "-W", "fftools/ffmpeg.o", "V=1", "ffmpeg_g"],
                                    cwd=target, text=True).splitlines()
    command = next(shlex.split(line) for line in reversed(lines) if " -o ffmpeg_g " in line)
    executable = directory / "ffmpeg"
    command[command.index("-o")+1] = str(executable)
    command.insert(1, str(obj))
    subprocess.run(command, cwd=target, check=True)
    return executable


def observe(executable, source):
    trace = executable.parent / (source.stem + ".trace")
    command = [executable, "-nostdin", "-v", "error", "-threads", "1", "-f", "vvc", "-i", source,
               "-threads", "1", "-c:v", "rawvideo", "-f", "framecrc", "-"]
    run = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                         env=os.environ | {"VVC_INTER_TRACE": str(trace)}, check=True)
    return run.stdout, trace.read_bytes().splitlines() if trace.exists() else []


def compare(stock, checked, cases, output):
    with ThreadPoolExecutor() as pool:
        bins = tuple(pool.map(traced_ffmpeg, (stock, checked), (output/"stock", output/"checked")))
    results = {}
    for case in cases:
        with ThreadPoolExecutor() as pool:
            ref, got = tuple(pool.map(lambda exe: observe(exe, case), bins))
        if ref != got:
            different = next((i for i, (a,b) in enumerate(zip(ref[1], got[1])) if a != b), None)
            raise ValueError(f"{case.name}: frames equal {ref[0] == got[0]}, CU counts "
                             f"{len(ref[1])}/{len(got[1])}, first differing CU {different}")
        flags = {name:0 for name in (*NAMES.values(), "ibc", "explicit")}
        for row in got[1]:
            fields = row.split(b" ", 30)
            for i, name in NAMES.items():
                flags[name] += int(fields[i]) != 0
            flags["ibc"] += int(fields[5]) == 4
            flags["explicit"] += int(fields[14]) == 0
        results[case.name] = {"frames":sum(row.startswith(b"0,") for row in got[0].splitlines()),
                              "coding_units":len(got[1]), "observed":flags}
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("checked", type=Path)
    parser.add_argument("samples", type=Path)
    parser.add_argument("--case", action="append", type=Path)
    parser.add_argument("--json", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory(prefix="vvc-ctu-inter-") as tmp:
        results = compare(args.stock.resolve(), args.checked.resolve(),
                          [args.samples.resolve()/f for f in (args.case or CASES)], Path(tmp))
    report = json.dumps(results, indent=2)
    if args.json:
        args.json.write_text(report+"\n")
    print(report)
