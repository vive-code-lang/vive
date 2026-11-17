"""Compare registered VP9 packet clocks, reference slots, ownership and errors."""
import argparse
from collections import Counter
import errno
import gzip
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link


def client(build, exe):
    args = client_link(build)
    args[args.index("ffprobe_g")] = str(exe)
    # This script uses av_max_alloc through the common packet client. Calls
    # to the underlying allocator and packet APIs need no linker interposer.
    underlying = ("av_new_packet", "av_packet_copy_props", "av_fast_realloc", "av_reallocp")
    args[1:1] = ['-DFILTER_NAME="vp9_raw_reorder"', '-DINPUT_CODEC=AV_CODEC_ID_VP9',
                 *["-D__real_" + name + "=" + name for name in underlying],
                 "-I.", "-Isrc", str(HERE.parent / "h264_annexb/client.c")]
    subprocess.run(args, cwd=build, check=True)


def header(profile, kind="inter", shown=1, resilient=1, mask=0, intra=0, color=0,
           sync=0x498342, slot=0):
    fields = [(2, 2), (profile & 1, 1), (profile >> 1, 1)]
    if profile == 3:
        fields.append((0, 1))
    fields.append((kind == "existing", 1))
    if kind == "existing":
        fields.append((slot, 3))
    else:
        fields.extend(((kind == "inter", 1), (shown, 1), (resilient, 1)))
        if kind == "key":
            fields.append((sync, 24))
        else:
            if not shown:
                fields.append((intra, 1))
            if not resilient:
                fields.append((0, 2))
            if intra:
                fields.append((sync, 24))
                if profile:
                    if profile >= 2:
                        fields.append((0, 1))
                    fields.append((color, 3))
                    if color != 7:
                        fields.append((0, 1))
                    if profile & 1:
                        fields.append((0, 1 if color == 7 else 3))
            fields.append((mask, 8))
    bits = "".join(f"{value:0{width}b}" for value, width in fields)
    bits += "0" * (-len(bits) % 8)
    return int(bits, 2).to_bytes(len(bits) // 8, "big") + b"\0"


def send(data, pts, dts):
    return f"P:{pts}:{dts}:" + data.hex()


def exercise(frames, times, flush=False):
    ops = ["R"]
    for index, (packet, pts) in enumerate(zip(frames, times, strict=True)):
        ops.extend([send(packet, pts, index - 9), *(["H"] * 5)])
        if flush and index == 1:
            ops.extend(("F", "L"))
    return [*ops, "E", *(["H"] * (2 * len(frames) + 3)), "X", "T", "U", "L"]


def cases():
    nopts = -(1 << 63)
    for profile in range(4):
        a, b, c = [header(profile, mask=mask) for mask in (1, 2, 4)]
        shown = header(profile, "existing", slot=0)[:2]
        yield f"out-of-order-{profile}", exercise([a, b, c], [100, -50, 10]), [a, b, c, shown]
        yield f"no-pts-{profile}", exercise([a, b, c], [nopts, 0, 0]), None
        yield f"flush-{profile}", exercise([a, b, c], [-50, 100, 10], flush=True), None
        for slot in range(8):
            frames = [header(profile, "key"), header(profile, mask=1 << slot),
                      header(profile, "existing", slot=slot), header(profile)]
            yield f"slot-{profile}-{slot}", exercise(frames, [70, -1, 0, -13]), None
        for show in (0, 1):
            for resilient in (0, 1):
                for color in (0, 7):
                    middle = header(profile, shown=show, resilient=resilient, intra=not show,
                                    mask=255, color=color)
                    yield (f"intra-{profile}-{show}-{resilient}-{color}",
                           exercise([header(profile, "key"), middle, a], [10, 10, 20]), None)
        for i, bad in enumerate((b"\0", header(profile, "key", sync=0x498341), b"\xbe\0", b"\x80\xc0")):
            yield f"reject-{profile}-{i}", exercise([bad, a, c], [0, 10, 5]), None
        yield (f"retry-show-{profile}",
               [send(a, 100, 0), "H", send(b, -50, 1), "H", "E", "H", "H", "R:1",
                "H", "R", "X", "T", "U", "L"], [a, b, shown])
    key = header(0, "key")
    yield ("retry-input-allocation", [send(key, 1, 0), "R:1", send(key, 2, 1), "H",
                                       "E", "H", "R", "X", "T", "U", "L"], [key])
    masks = [1, 21, 128, 170, 255, 17, 0, 4, 8]
    yield "mixed", exercise([header(0, mask=m) for m in masks], [0, -9, 7, 9, nopts, -1, 1, 0, 0]), None
    short = header(3, shown=0, resilient=0, intra=1, mask=7)
    for end in range(len(short) + 1):
        yield f"truncated-{end}", exercise([short[:end], header(3, mask=3)], [1, 2]), None


def trace(exe, ops):
    result = subprocess.run([exe, "", *ops], capture_output=True,
                            env=os.environ | {"ANNEX_DEBUG": "1"})
    return result.returncode, result.stdout, re.sub(rb" @ 0x[0-9a-fA-F]+", b" @ context", result.stderr)


def check(stock, vive, work, media):
    work.mkdir(parents=True, exist_ok=True)
    programs = [work / "client-stock", work / "client-vive"]
    for build, exe in zip((stock, vive), programs):
        client(build, exe)
    counts = Counter()
    with gzip.open(work / "packets.jsonl.gz", "wt") as records:
        for name, ops, expected in cases():
            control, actual = [trace(exe, ops) for exe in programs]
            assert control == actual and actual[0] == 0, (name, control, actual)
            _, stdout, stderr = actual
            rows = [line.split(b"\t") for line in stdout.splitlines()]
            packets = [r for r in rows if r[0] == b"P"]
            held = [r for r in rows if r[0] == b"T"]
            owners = [r for r in rows if r[0] == b"D"]
            assert [r[1:11] + r[12:] for r in packets] == [r[1:11] + r[12:] for r in held], name
            assert all(r[2:] == [b"1", b"1"] for r in owners), name
            payloads = [bytes.fromhex(r[-1].decode()) for r in packets]
            if expected is not None:
                assert payloads == expected, (name, payloads, expected)
            if name.startswith("retry-"):
                assert [b"R", str(-errno.ENOMEM).encode(), b"0"] in rows, name
            counts.update(contexts=1, inputs=len(owners), packets=len(packets), held=len(held),
                          bytes=sum(map(len, payloads)))
            print(json.dumps(dict(case=name, stdout=stdout.decode(), stderr=stderr.decode())), file=records)
        # A transient packet owns its input until display or failure. Upstream
        # 8.1.1 forgets that input if allocating an older show packet fails here.
        ops = [send(header(0, mask=1), 100, 0), "R", send(header(0, mask=2), -50, 1), "R",
               send(header(0), 300, 2), "H", "H", "R:1", "R", "E", "H", "R", "X", "T", "U", "L"]
        control, actual = [trace(exe, ops) for exe in programs]
        assert actual[0] == 0 and control[0] in (0, 3) and control[2] == actual[2]

        def packet_rows(stdout):
            return [row for row in stdout.splitlines() if not row.startswith((b"L\t3\t", b"D\t3\t"))]

        assert packet_rows(control[1]) == packet_rows(actual[1])
        assert b"D\t3\t1\t1" in actual[1] and b"R\t-1094995529\t0" in actual[1]
        held = [row for row in actual[1].splitlines() if row.startswith(b"T\t")]
        counts.update(contexts=1, inputs=3, packets=len(held), held=len(held),
                      bytes=sum(len(bytes.fromhex(row.split(b"\t")[-1].decode())) for row in held),
                      stock_transient_inputs_unreleased=int(control[0] == 3))
        print(json.dumps(dict(case="refused-transient", stock=control[1].decode(),
                              vive=actual[1].decode(), stderr=actual[2].decode())), file=records)
    if media:
        args = ["-nostdin", "-v", "error", "-xerror", "-i", media, "-map", "0:v:0", "-c", "copy",
                "-bsf:v", "vp9_superframe_split,vp9_raw_reorder", "-f", "framecrc", "pipe:1"]
        products = [subprocess.check_output([build / "ffmpeg", *args]) for build in (stock, vive)]
        assert products[0] == products[1]
        counts["media_packets"] = sum(line.startswith(b"0,") for line in products[0].splitlines())
        assert counts["media_packets"]
    (work / "summary.json").write_text(json.dumps(counts, indent=2) + "\n")
    print(dict(counts))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "work"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--media", type=Path, help="an original VP9 stream with superframes")
    args = parser.parse_args()
    check(args.stock.resolve(), args.vive.resolve(), args.work.resolve(), args.media)
