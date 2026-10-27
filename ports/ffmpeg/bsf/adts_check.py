"""Exercise the registered AAC ADTS bitstream filter and its first-packet state."""
import argparse
import errno
import itertools
import json
import os
from pathlib import Path
import platform
import subprocess
import tempfile

import check

HERE = Path(__file__).resolve().parent
INVALID = -int.from_bytes(b"INDA", "little")
UNSUPPORTED = -int.from_bytes(b"PAWE", "little")


def header(profile=1, freq=3, channels=2, crc=False, blocks=0, length=23):
    fields = ((0xfff, 12), (0, 1), (0, 2), (not crc, 1), (profile, 2),
              (freq, 4), (0, 1), (channels, 3), (0, 4), (length, 13), (0x7ff, 11), (blocks, 2))
    return int("".join(f"{int(v):0{n}b}" for v, n in fields), 2).to_bytes(7, "big") + (b"\xc3\x11" if crc else b"")


def padded(bits):
    bits += "0" * (-len(bits) % 8)
    return int(bits, 2).to_bytes(len(bits) // 8, "big")


def pce(channels, mixdown, comment):
    front, side, back, lfe, data, coupling = channels
    body = "1001010101" + "".join(f"{n:0{w}b}" for n, w in zip(channels, (4, 4, 4, 2, 3, 4)))
    body += "".join("0" if setting is None else "1" + format(setting, f"0{w}b")
                    for setting, w in zip(mixdown, (4, 4, 3)))
    for count, width in ((front + side + back, 5), (lfe + data, 4), (coupling, 5)):
        body += "".join(format((i * 9 + 3) % (1 << width), f"0{width}b") for i in range(count))
    trailer = bytes([len(comment)]) + comment
    return padded("101" + body) + trailer, padded(body) + trailer


def vectors():
    lines, public = [], []
    def init(ex=b""):
        lines.append("I " + (ex.hex() or "-"))
        public.append("I 0")
    def send(packet, skip=None, extra=b"", error=0, deny=False, replace=False):
        lines.append(f"P {packet.hex()} {int(deny)} {int(replace)}")
        if error:
            public.append(f"P {error} - - -")
        else:
            public.append(f"P 0 {skip} {packet[skip:].hex() or '-'} {extra.hex() or '-'}")
    tail = b"\xb1\xa6\x90"
    for profile, freq, channels, crc, blocks in itertools.product(range(4), range(16), range(1, 8), (False, True), range(4)):
        init()
        hdr = header(profile, freq, channels, crc, blocks)
        config = ((profile + 1) << 11 | freq << 7 | channels << 3).to_bytes(2, "big")
        error = INVALID if freq >= 13 else UNSUPPORTED if crc and blocks else 0
        send(hdr + tail, len(hdr), config, error)
    init()
    for n in range(1, 8):
        send(header()[:n], error=INVALID)
    send(b"\0" * 12, error=INVALID)
    send(header(length=6) + tail, error=INVALID)
    send(header(crc=True)[:8], error=INVALID)
    send(header(channels=0) + bytes([0]), error=UNSUPPORTED)
    first = header() + tail
    send(first, error=-errno.ENOMEM, deny=True)
    send(first, 7, bytes.fromhex("1190"), replace=True)
    send(header(crc=True, channels=0) + tail, 9, bytes.fromhex("5a"), replace=True)
    lines.extend(("E", "F")); public.extend(("E", "F"))
    send(header(freq=4) + tail, 7)
    init(bytes.fromhex("1190"))
    send(tail, 0)
    send(b"\0", error=INVALID)
    send(first, 7, bytes.fromhex("1190"))
    for channels, mixdown, comment in itertools.product(
            ((0, 0, 0, 0, 0, 0), (1, 2, 3, 1, 0, 2), (15, 15, 15, 3, 7, 15)),
            ((None, None, None), (3, 5, 6), (None, 11, 0)),
            (b"", b"\xff\x11\0", bytes(range(255)))):
        init()
        packet_pce, side_pce = pce(channels, mixdown, comment)
        hdr = header(channels=0)
        send(hdr + packet_pce + tail, len(hdr + packet_pce), bytes.fromhex("1180") + side_pce)
        send(hdr + tail, 7)
    for invalid_config in ("11f8", "."):
        lines.append("I " + invalid_config)
        public.append(f"I {INVALID}")
    return lines, public


def public_cases(exe, lines, expected, *args):
    run = subprocess.run([exe, *args], input=("\n".join(lines) + "\n").encode(), capture_output=True)
    if run.returncode or b"Sanitizer" in run.stderr or b"runtime error:" in run.stderr:
        raise AssertionError((run.returncode, run.stderr[-1800:]))
    actual = run.stdout.decode().splitlines()
    assert len(actual) == len(expected)
    for i, (value, wanted) in enumerate(zip(actual, expected)):
        if value != wanted:
            raise AssertionError((i, lines[i], value, wanted))


def media(stock, vive, reference, work):
    pcm = b"".join(((i * 779) % 47001 - 23500).to_bytes(2, "little", signed=True) for i in range(25000))
    source = work / "mono.aac"
    wire = check.output(reference, "-nostdin", "-v", "error", "-f", "s16le", "-ar", "48000", "-ac", "1",
                        "-i", "pipe:0", "-c:a", "aac", "-f", "adts", "pipe:1", data=pcm)
    source.write_bytes(wire)
    units = []
    offset = 0
    while offset < len(wire):
        frame = wire[offset:offset + 7]
        assert len(frame) == 7 and frame[0] == 255 and frame[1] >> 4 == 15
        count = ((frame[3] & 3) << 11) | (frame[4] << 3) | (frame[5] >> 5)
        header_size = 7 if frame[1] & 1 else 9
        assert header_size < count <= len(wire) - offset
        units.append(wire[offset + header_size:offset + count])
        offset += count
    results = []
    explicit = {}
    for pipe, (fmt, automatic) in itertools.product((False, True), (("data", False), ("ipod", False), ("ipod", True))):
        pair = []
        for i, build in enumerate((stock, vive)):
            out = work / f"{i}.{fmt}"
            args = ["-nostdin", "-v", "verbose", "-xerror", "-f", "aac", "-i", "pipe:0" if pipe else source,
                    "-map", "0:a:0", "-c:a", "copy"]
            if not automatic:
                args += ["-bsf:a", "aac_adtstoasc"]
            args += ["-map_metadata", "-1", "-fflags", "+bitexact", "-f", fmt, out]
            run = subprocess.run([build / "ffmpeg", *args], input=wire if pipe else None, capture_output=True, check=True)
            assert (b"Automatically inserted bitstream filter 'aac_adtstoasc'" in run.stderr) == automatic
            pair.append(out.read_bytes())
            if fmt == "data":
                assert pair[-1] == b"".join(units)
            else:
                rows = json.loads(subprocess.check_output([reference.with_name("ffprobe"), "-v", "error",
                    "-show_entries", "packet=pts,dts,size", "-of", "json", out]))["packets"]
                assert [(int(row["pts"]), int(row["dts"]), int(row["size"])) for row in rows] == [
                    (1024 * j, 1024 * j, len(unit)) for j, unit in enumerate(units)]
            out.unlink()
        assert pair[0] == pair[1] and pair[0]
        if automatic:
            assert pair[0] == explicit[pipe]
        elif fmt == "ipod":
            explicit[pipe] = pair[0]
        results.append({"input": "pipe" if pipe else "file", "format": fmt, "automatic": automatic,
                        "bytes": len(pair[0])})
    return {"encoded_adts_bytes": len(wire), "access_units": len(units), "commands": results}


def main(args):
    stock, checked, core = args.stock.resolve(), args.checked.resolve(), args.core.resolve()
    cc = os.environ.get("CC", "cc")
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        lines, expected = vectors()
        for arm, build in (("stock", stock), ("checked", checked), ("sanitized", checked)):
            folder = work / arm
            folder.mkdir()
            objects = check.checked_objects(checked, folder, core / "runtime", cc) if arm == "sanitized" else ()
            exe = check.client(build, folder, fixture="audio_probe.c", instrumentation=objects)
            public_cases(exe, lines, expected)
            if arm != "stock":
                truncated = (header(channels=0) + b"\xa0").hex()
                public_cases(exe, ["I -", f"P {truncated} 0 0"], ["I 0", f"P {INVALID} - - -"])
        changed = work / "changed"
        changed.mkdir()
        src = changed / "adts.vive"
        original = (HERE / "adts.vive").read_text()
        original = original.replace("../../../core/std", os.path.relpath(HERE.parents[2] / "core/std", changed))
        src.write_text(original.replace("add object object 1", "add object object 2"))
        c, obj = changed / "adts.c", changed / "adts.o"
        with c.open("w") as data:
            subprocess.run([core / ".lake/build/bin/nativeC", "export", src, "bsf_adts_plan", "vive_bsf_adts_plan"],
                           stdout=data, check=True)
        subprocess.run([cc, "-std=c11", "-O3", "-I", core / "runtime", "-c", c, "-o", obj], check=True)
        mutant = check.client(checked, changed, replacements=[obj], fixture="audio_probe.c")
        sample = ["I -", f"P {(header() + bytes.fromhex('040506')).hex()} 0 0"]
        mut = ["I 0", "P 0 7 040506 1990"]
        public_cases(mutant, sample, mut)
        symbol = "vive_bsf_adts_plan"
        for build in (stock, checked):
            imports = subprocess.check_output(["nm", "-u", build / "libavcodec/bsf/aac_adtstoasc.o"], text=True)
            assert (symbol in imports) == (build == checked)
            assert ("vive_bsf_filter_transform" in imports) == (build == checked)
        result = {"ffmpeg": "239f2c733de417201d7ad3b3b8b0d9b63285b2b1", "platform": platform.platform(),
                  "compiler": args.revision, "packet_cases_per_build": sum(row.startswith("P ") for row in lines),
                  "contexts_per_build": sum(row.startswith("I ") for row in lines),
                  "arms": ["stock", "checked", "ASan+UBSan"],
                  "bounded_pce_refusal": ["checked", "ASan+UBSan"],
                  "mutated_asc": "1990", "stock_asc": "1190",
                  "media": media(stock, checked, args.reference.resolve(), work)}
        args.out.write_text(json.dumps(result, indent=2) + "\n")
    print("Matched", result["packet_cases_per_build"], "public ADTS packets per build and six complete commands.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "checked", "core", "reference", "out"):
        parser.add_argument("--" + name, required=True, type=Path)
    parser.add_argument("--revision", required=True)
    main(parser.parse_args())
