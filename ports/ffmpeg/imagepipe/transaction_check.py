"""Exercise named read_packet ownership, signed limits and PGM filename selection."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from imagepipe.build import PIPES
from upstream.avclient import client_link


def compile_client(build, source, output, objects=(), optimization="-O2"):
    link = client_link(build)
    i = link.index("ffprobe_g")
    link[i:i + 1] = [output, optimization, "-DHAVE_AV_CONFIG_H", "-I.", "-Isrc", HERE / source, *objects]
    subprocess.run(link, cwd=build, check=True)


def rows(client, mode):
    args = [client, mode, *(name + "_pipe" for name in PIPES)]
    return subprocess.check_output(args, text=True).splitlines()


def grade(stock, vive, work):
    work.mkdir(parents=True, exist_ok=True)
    comparisons = []
    public = []
    suffix = []
    for tag, build in (("stock", stock), ("vive", vive)):
        client = work / (tag + "-transaction")
        compile_client(build, "transaction_client.c", client)
        records = rows(client, "ordinary")
        (work / (tag + "-direct.tsv")).write_text("\n".join(records) + "\n")
        comparisons.append(records)
        suffix.append(subprocess.check_output([client, "suffix"], text=True))
        if tag == "vive":
            limits = rows(client, "limits")
            (work / "limits.tsv").write_text("\n".join(limits) + "\n")
        client = work / (tag + "-public")
        compile_client(build, "io.c", client)
        public.append(subprocess.check_output([client]))
    assert len(comparisons[0]) == len(comparisons[1]) == len(PIPES) * 21
    disposed = {"empty", "read-error", "read-eof", "retry-fail", "twice-eof", "retry-error"}
    for original, selected in zip(*comparisons, strict=True):
        prefix, stock_buf = original.rsplit(" ", 1)
        fields, vive_buf = selected.rsplit(" ", 1)
        assert prefix == fields, (original, selected)
        parts = prefix.split()
        assert int(vive_buf) == (parts[2] == "0")
        assert (stock_buf != vive_buf) == (parts[1] in disposed)
    assert len(limits) == len(PIPES) * 3
    for line in limits:
        fields = line.split()
        initial = {"count-limit": [2**31-1, 0, 0], "number-limit": [0, 2**31-1, 0],
                   "pts-limit": [0, 0, 2**63-1]}[fields[1]]
        assert int(fields[2]) == -34 and list(map(int, fields[3:6])) == initial and fields[-1] == "0", line
    assert public[0] == public[1]
    (work / "public.txt").write_bytes(public[1])
    assert suffix[0] == suffix[1]
    assert [tuple(map(int, l.split()[1:])) for l in suffix[1].splitlines()] == [
        (0, 52) if 3 <= i <= 6 else (52, 0) for i in range(12)]
    (work / "suffix.txt").write_text(suffix[1])
    return dict(formats=len(PIPES), ordinary=len(comparisons[1]), earlier_drops=len(disposed)*len(PIPES),
                counter_limits=len(limits), public_custom_io=5, suffix_cases=12)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for key in ("stock", "vive", "work"):
        p.add_argument("--" + key, type=Path, required=True)
    args = p.parse_args()
    result = grade(args.stock.resolve(), args.vive.resolve(), args.work.resolve())
    (args.work / "result.json").write_text(json.dumps(result, indent=2) + "\n")
    print(result)
