"""Select checked read, header, and suffix mutations in the original FFmpeg registrations."""
import argparse
import json
import os
from pathlib import Path
import shlex
import subprocess

from transaction_check import PIPES, compile_client, rows

CHANGES = {
    "initial": ("packet", "read", "initial: eq loop 0 -> check seek", "initial: eq loop 0 -> check check"),
    "retry": ("packet", "read", "  set retry loop", "  set retry 0"),
    "counter": ("packet", "read", "advance: add next_count count 1", "advance: add next_count count 2"),
    "short": ("packet", "read", "  set value count\n  return ok\nend", "  sub value count 1\n  return ok\nend"),
    "parsing": ("header", "initial", "  set parsing 1", "  set parsing 0"),
    "suffix": ("probe", "gray", "0x7576 1 0", "0x7577 1 0"),
    "leak": ("packet", "read", "abandon: call discard_packet packet -> dropped dropped", "abandon: jump dropped"),
    "double": ("packet", "read", "dropped: set status failure",
               "dropped: call discard_packet packet -> second_disposal second_disposal\nsecond_disposal: set status failure"),
}


def select(args, tag, change):
    module, entry, old, new = change
    d = args.work / tag
    d.mkdir(exist_ok=True)
    source = d / (module + ".vive")
    body = (args.source / source.name).read_text()
    assert body.count(old) == 1, tag
    if module == "probe":
        markers = args.source.parent / "jpeg_probe_markers.vive"
        body = body.replace("../jpeg_probe_markers.vive", os.path.relpath(markers, d))
    source.write_text(body.replace(old, new))
    entry = "imagepipe_" + entry
    cmd = [args.native, "export", source, entry, "vive_" + entry]
    if module == "packet":
        cmd += ["--trust-foreign-module", source]
    result = subprocess.run(cmd, capture_output=True)
    (d / "export.stderr").write_bytes(result.stderr)
    if tag in ("leak", "double"):
        error = "must be vacant" if tag == "leak" else "not definitely live"
        assert result.returncode and error in result.stderr.decode(), result.stderr
        return None
    result.check_returncode()
    generated = d / "entry.c"
    generated.write_bytes(result.stdout)
    obj = d / "entry.o"
    subprocess.run([args.cc, "-O3", "-std=c11", "-fPIC", "-I", args.runtime, "-include",
                    args.source / "vive_imagepipe.h", "-c", generated, "-o", obj], check=True)
    return obj


def short_program(args, obj):
    target = obj.parent / "ffprobe"
    raw = subprocess.check_output(["make", "-snW", "libavformat/libavformat.a", "V=1", "ffprobe_g"],
                                  cwd=args.vive, text=True)
    link, = [shlex.split(line) for line in raw.splitlines() if " -o ffprobe_g " in line]
    link[link.index("ffprobe_g")] = str(target)
    link.insert(1, str(obj))
    subprocess.run(link, cwd=args.vive, check=True)
    results = []
    for name in PIPES:
        path = next(iter(sorted((args.fixtures / name).iterdir())))
        data = path.read_bytes()
        for pipe in (False, True):
            opts = ["-v", "quiet", "-f", name + "_pipe", "-fflags", "+noparse+nofillin", "-frame_size", str(len(data)),
                    "-i", "pipe:0" if pipe else path, "-show_entries", "packet=size", "-of", "json"]
            sizes = [int(json.loads(subprocess.check_output([prog, *opts], input=data if pipe else None))
                         ["packets"][0]["size"]) for prog in (args.vive / "ffprobe", target)]
            assert sizes == [len(data), len(data) - 1], (name, pipe, sizes)
            results.append([name, "pipe" if pipe else "file", *sizes])
    path = obj.parent / "sequence.bmp"
    path.write_bytes(next((args.fixtures / "bmp").iterdir()).read_bytes())
    opts = ["-v", "quiet", "-f", "image2", "-pattern_type", "none", "-i", path, "-show_packets", "-show_data", "-of", "json"]
    assert subprocess.check_output([args.vive / "ffprobe", *opts]) == subprocess.check_output([target, *opts])
    for name, fmt in (("bmp", "image2pipe"), ("jpegxl", "jpegxl_pipe")):
        sample = next((args.fixtures / name).iterdir()).read_bytes()
        opts = ["-v", "quiet", "-f", fmt, "-fflags", "+noparse+nofillin", "-frame_size", str(len(sample)),
                "-i", "pipe:0", "-show_entries", "packet=size", "-of", "json"]
        sizes = [int(json.loads(subprocess.check_output([exe, *opts], input=sample))["packets"][0]["size"])
                 for exe in (args.vive / "ffprobe", target)]
        assert sizes == [len(sample), len(sample)], (fmt, sizes)
        results.append([fmt, "native-stdin", *sizes])
    return results


def run(args):
    args.work.mkdir(parents=True, exist_ok=True)
    prod = args.work / "original"
    compile_client(args.vive, "transaction_client.c", prod)
    before = rows(prod, "ordinary")
    receipt = {}
    for tag, change in CHANGES.items():
        obj = select(args, tag, change)
        if obj is None:
            receipt[tag] = (args.work / tag / "export.stderr").read_text().strip()
            continue
        client = obj.parent / "client"
        compile_client(args.vive, "transaction_client.c", client, [obj])
        if tag == "suffix":
            scores = [subprocess.check_output([prog, "suffix"]).splitlines() for prog in (prod, client)]
            differences = [i for i, pair in enumerate(zip(*scores, strict=True)) if pair[0] != pair[1]]
            assert differences == [3, 4, 5, 6]
            receipt[tag] = {"changed_suffixes": differences}
        else:
            changed = [b for a, b in zip(before, rows(client, "ordinary"), strict=True) if a != b]
            names = {x.split()[0] for x in changed}
            assert names == {x + "_pipe" for x in PIPES}
            (obj.parent / "changes.tsv").write_text("\n".join(changed) + "\n")
            receipt[tag] = {"names": len(names), "rows": len(changed), "cases": sorted({x.split()[1] for x in changed})}
        if tag == "short":
            receipt[tag]["programs"] = short_program(args, obj)
    (args.work / "results.json").write_text(json.dumps(receipt, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for opt in ("vive", "fixtures", "work", "native", "runtime"):
        parser.add_argument("--" + opt, type=lambda s: Path(s).resolve(), required=True)
    parser.add_argument("--source", type=lambda s: Path(s).resolve(), default=Path(__file__).resolve().parent)
    parser.add_argument("--cc", default="cc")
    run(parser.parse_args())
