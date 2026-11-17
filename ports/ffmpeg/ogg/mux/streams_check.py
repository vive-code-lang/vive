"""Check Xiph refusal outputs, Ogg serial collision handling and page allocation errors."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "upstream"))
from avclient import client_link


def client(build, source, out, objects):
    native = (build / "src").resolve()
    link = client_link(build)
    at = link.index("ffprobe_g")
    link[at:at + 1] = [out, "-std=c17", "-DHAVE_AV_CONFIG_H", "-I", build, "-I", source, "-I", native,
                        "-I", native / "libavformat", "-I", native / "compat/stdbit",
                        "-I", build.parent / "link", HERE / "streams_probe.c", *objects]
    subprocess.run(link, cwd=build, check=True)
    return out


def compare(stock, checked, args=()):
    old, new = [subprocess.check_output([exe, *args]).splitlines() for exe in (stock, checked)]
    assert len(old) == len(new)
    for i, (a, b) in enumerate(zip(old, new)):
        assert a == b, (i, a, b)
    return old


def main(stock, candidate, out, corrected):
    out.mkdir(parents=True, exist_ok=True)
    ref = client(stock, stock / "src", out / "native-streams", [])
    test = client(candidate, candidate / "src", out / "surface-streams", [])
    rows = compare(ref, test)
    initial = [r for r in rows if r.startswith(b"init ")]
    assert len(initial) == 8 and any(b": 0 0 6 " in r for r in initial)
    qualified = clocks = 0
    if corrected:
        native = client(stock, corrected, out / "allocation-reference", [])
        extra = compare(native, test, ("allocation",))
        faults = [row for row in extra if row.startswith(b"init ")]
        assert len(faults) == 7 and sum(b": 0 -12 " in r for r in faults) == 6
        qualified = len(faults)
        clocks = sum(row.startswith(b"arithmetic ") for row in extra)
        assert clocks == 32
    print(f"{len(rows) - len(initial)} Xiph calls, {len(initial)} stream-init histories, "
          f"{qualified} corrected-C allocation and {clocks} signed-clock histories matched")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("candidate", type=Path)
    p.add_argument("--corrected-source", type=Path, help="source overlay with the independent native Ogg repairs")
    p.add_argument("--out", type=Path, required=True)
    a = p.parse_args()
    main(a.stock.resolve(), a.candidate.resolve(), a.out.resolve(),
         a.corrected_source.resolve() if a.corrected_source else None)
