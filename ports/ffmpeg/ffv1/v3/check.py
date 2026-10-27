"""Compare independently authored planar frames and complete v3 packets to FFmpeg."""
import argparse
from fractions import Fraction
import json
import os
import select
import time
from pathlib import Path
import platform
import struct
import subprocess
import sys
import tempfile

from codec import Codec, Native, Refused
from file import write_avi, SUBSAMPLING

PIN = "239f2c733de417201d7ad3b3b8b0d9b63285b2b1"
CODERS = ("rice", "range_def", "range_tab")


def media(command, data=None, check=True):
    env = os.environ.copy()
    if Path(command[0]).name in ("ffmpeg", "ffprobe"):
        env.pop("LD_PRELOAD", None)
    p = subprocess.run(command, input=data, capture_output=True, timeout=30, env=env)
    if check and p.returncode:
        raise ValueError((command, p.returncode, p.stderr.decode(errors="replace")))
    return p


def data_bytes(dump):
    return b"".join(bytes.fromhex(line[10:49]) for line in dump.splitlines() if line)


def packet_info(probe, movie):
    entries = "packet=pts,dts,duration,flags,size,data:stream=codec_name,pix_fmt,width,height,time_base,extradata,extradata_size"
    data = json.loads(media([probe, "-v", "error", "-select_streams", "v:0", "-show_packets", "-show_streams",
                             "-show_data", "-show_entries", entries, "-of", "json", movie]).stdout)
    return data["streams"][0], data["packets"]


def stock_packets(stock, source):
    stream, packets = packet_info(stock.parent / "ffprobe", source)
    return stream["width"], stream["height"], data_bytes(stream["extradata"]), [data_bytes(p["data"]) for p in packets]


def pixels(w, h, depth, shifts, alpha):
    planes = [(w, h), *(((w + (1 << shifts[0]) - 1) >> shifts[0],
                           (h + (1 << shifts[1]) - 1) >> shifts[1]),) * 2]
    if alpha:
        planes.append((w, h))
    frames, mask = [], (1 << depth) - 1
    for f in (0, 0, 1, 2, 3, 4):
        fields = []
        for p, (pw, ph) in enumerate(planes):
            for y in range(ph):
                for x in range(pw):
                    if f == 1:
                        v = mask if x < 3 and (y + p) % 3 else 0
                    elif f == 2:
                        v = mask if ((x // 5) + y + p) % 2 else 0
                    else:
                        v = (71*x + 31*x*x + 171*y + 961*p + f*29) ^ ((x+y*p) << (depth // 2))
                    fields.append((v & mask).to_bytes((depth+7)//8, "little"))
        frames.append(b"".join(fields))
    return frames


def run_case(stock, native, folder, pix, w, h, coder, context, slices, ec, gop, field=0):
    name = f"{pix}-{w}x{h}-{CODERS[coder]}-ctx{context}-s{slices}-ec{ec}-g{gop}"
    if field:
        name += "-field" + str(field)
    filters = ["-vf", "setsar=4/3,setfield=" + ("tff", "bff", "prog")[field-1]] if field else []
    alpha = pix.startswith("yuva")
    layout = pix.removeprefix("yuva" if alpha else "yuv")
    shifts = SUBSAMPLING[layout[:3]]
    depth = int(layout[4:-2]) if layout.endswith("le") else 8
    frames = pixels(w, h, depth, shifts, alpha)
    raw = b"".join(frames)
    source, output = folder / (name + "-stock.avi"), folder / (name + "-vive.avi")
    media([stock, "-v", "error", "-y", "-threads", "1", "-f", "rawvideo", "-pix_fmt", pix, "-s", f"{w}x{h}",
           "-r", "7", "-i", "pipe:0", "-threads", "1", "-c:v", "ffv1", "-level", "3", "-coder", CODERS[coder],
           *filters, "-context", str(context), "-slices", str(slices), "-slicecrc", str(ec), "-g", str(gop), source], raw)
    width, height, extra, packets = stock_packets(stock, source)
    decoder = Codec(native, width, height, extra)
    encoder = Codec(native, w, h, depth=depth, shifts=shifts, alpha=alpha, coder=coder,
                    grid=(decoder.columns, decoder.rows), ec=ec, intra=int(gop == 1))
    assert extra == encoder.extra == decoder.private(extra, 1), (name, "codec configuration")
    keys, ours = [], []
    for i, (packet, expected) in enumerate(zip(packets, frames, strict=True)):
        recovered, key = decoder.decode(packet)
        assert recovered == expected and key == int(i % gop == 0), (name, i, "decode")
        assert decoder.sar == ((4, 3) if field else (0, 1)) and decoder.picture_structure == (field or 3)
        ours.append(encoder.encode(expected, key, context, decoder.sar, decoder.picture_structure))
        keys.append(key)
        assert ours[-1] == packet, (name, i, "packet bytes", len(ours[-1]), len(packet))
    with output.open("wb") as f:
        write_avi(native, encoder, f, Fraction(7), zip(ours, keys, strict=True))
    for avi in (source, output):
        p = media([stock, "-v", "error", "-threads", "1", "-err_detect", "explode", "-i", avi,
                   "-f", "rawvideo", "-pix_fmt", pix, "pipe:1"])
        assert p.stdout == raw, (name, avi.name, "stock decode")
    probe = stock.parent / "ffprobe"
    assert packet_info(probe, source) == packet_info(probe, output), (name, "probe bytes, flags or timing")
    return ({"profile": name, "format": pix, "width": w, "height": h, "frames": len(frames),
             "physical_coder": decoder.coder, "contexts": list(decoder.counts), "grid": [decoder.columns, decoder.rows],
             "config_bytes": len(extra), "slice_crc": ec, "raw_bytes": len(raw), "key_flags": keys,
             "packet_sizes": list(map(len, ours))},
            (decoder, packets, frames, keys))


def failures(native, mutant, sample, stock, folder, library):
    decoder, packets, frames, keys = sample
    w, h, extra = decoder.width, decoder.height, decoder.extra
    def fresh():
        return Codec(native, w, h, extra)
    caught = {}
    def reject(label, action):
        try:
            action()
        except Refused as e:
            caught[label] = str(e)
        else:
            raise AssertionError(label)
    bad = bytearray(extra)
    bad[-1] ^= 1
    reject("config CRC", lambda: Codec(native, w, h, bytes(bad)))
    reject("truncated configuration", lambda: Codec(native, w, h, extra[:5]))
    reject("delta before key", lambda: fresh().decode(packets[1]))
    reject("empty picture", lambda: fresh().decode(b""))
    reject("short footer", lambda: fresh().decode(packets[0][:-3]))
    bad = bytearray(packets[1])
    segs = decoder.split(bad)
    bad[len(segs[0][0]) - 1] ^= 1
    active = fresh()
    assert active.decode(packets[0]) == (frames[0], 1)
    reject("damaged delta slice", lambda: active.decode(bad))
    reject("delta after damaged picture", lambda: active.decode(packets[1]))
    assert active.decode(packets[2]) == (frames[2], 1)
    chunks = decoder.split(packets[0])
    duplicate = b"".join(s for s,_ in [chunks[0], chunks[1], chunks[1], *chunks[3:]])
    reject("repeated rectangle with intact CRC", lambda: fresh().decode(duplicate))
    reject("missing rectangle with intact CRC", lambda: fresh().decode(packets[0][:-len(chunks[-1][0])]))
    segment, payload = chunks[-1]
    # Regenerate a correct footer for a physically truncated entropy body.
    shorter = bytearray(segment[:max(2, payload//2)] + bytes(8))
    n, = native("ffv1_slice_seal", [shorter], len(shorter)-8, len(chunks)-1, 3, 1, 0)
    shortened = b"".join(s for s,_ in chunks[:-1]) + shorter[:n]
    reject("short entropy with valid CRC", lambda: fresh().decode(shortened))
    # Test stock's strict error behavior separately from default concealment.
    damaged = folder / "damaged.avi"
    with damaged.open("wb") as f:
        write_avi(native, decoder, f, Fraction(7), zip([packets[0], bytes(bad), *packets[2:]], keys, strict=True))
    p = media([stock, "-v", "error", "-threads", "1", "-xerror", "-err_detect", "explode", "-i", damaged,
               "-f", "rawvideo", "pipe:1"], check=False)
    assert b"CRC mismatch" in p.stderr, (p.returncode, p.stderr)
    cli = media([sys.executable, Path(__file__).with_name("file.py"), "--library", library, "decode"],
                damaged.read_bytes(), check=False)
    assert cli.returncode == 1 and cli.stdout == frames[0], (cli.returncode, len(cli.stdout))
    outcome = None
    if mutant:
        changed = Codec(mutant, w, h, extra)
        try:
            result, _ = changed.decode(packets[0])
        except Refused as e:
            outcome = f"refused {e}"
        else:
            assert result != frames[0], "range mutation did not alter decoded output"
            outcome = "different pixels"
    return {"refusals": caught, "next_key_recovered": True, "checked_prefix_bytes": len(cli.stdout),
            "stock_strict_exit": p.returncode, "stock_output_bytes": len(p.stdout), "stock_error": "CRC mismatch", "range_mutation": outcome}


def trained_case(stock, native, tmp):
    w, h = 96, 64
    frames = pixels(w, h, 10, (1, 0), True) * 4
    raw = b"".join(frames)
    opts = [stock, "-v", "error", "-y", "-f", "rawvideo", "-pix_fmt", "yuva422p10le", "-s", "96x64", "-r", "7",
            "-i", "pipe:0", "-threads", "1", "-c:v", "ffv1", "-level", "3", "-g", "3", "-slices", "4",
            "-coder", "range_tab", "-context", "1", "-slicecrc", "1", "-passlogfile", tmp / "stats"]
    source, result = tmp / "trained.avi", tmp / "trained-vive.avi"
    media([*opts, "-pass", "1", "-f", "null", "-"], raw)
    media([*opts, "-pass", "2", source], raw)
    _, _, extra, packets = stock_packets(stock, source)
    dec, enc = (Codec(native, w, h, extra) for _ in range(2))
    standard = Codec(native, w, h, depth=10, shifts=(1, 0), alpha=True, coder=2, grid=(dec.columns, dec.rows))
    nonneutral = sum(x != 128 for x in dec.initial)
    transitions = sum(x != y for x, y in zip(dec.table, standard.table))
    assert nonneutral and transitions and dec.private(extra, 1) == extra
    output = []
    for i, (packet, expected) in enumerate(zip(packets, frames, strict=True)):
        image, key = dec.decode(packet)
        assert image == expected and key == int(i % 3 == 0)
        ours = enc.encode(image, key, 1)
        assert ours == packet, i
        output.append((ours, key))
    with result.open("wb") as f:
        write_avi(native, enc, f, Fraction(7), output)
    assert packet_info(stock.parent / "ffprobe", source) == packet_info(stock.parent / "ffprobe", result)
    assert media([stock, "-v", "error", "-threads", "1", "-i", result, "-f", "rawvideo", "-pix_fmt", "yuva422p10le",
                  "pipe:1"]).stdout == raw
    return {"frames": len(frames), "raw_bytes": len(raw), "packet_bytes": sum(map(len, packets)),
            "config_bytes": len(extra), "non_neutral_initial_probabilities": nonneutral,
            "changed_transition_slots": transitions, "grid": [dec.columns, dec.rows]}


def stream_before_eof(stock, native, folder, sample, library):
    dec, packets, frames, keys = sample
    avi = folder / "stream.avi"
    with avi.open("wb") as f:
        write_avi(native, dec, f, Fraction(7), zip(packets, keys, strict=True))
    first = packets[0]
    chunk = b"00dc" + struct.pack("<I", len(first)) + first + bytes(len(first) & 1)
    wire = avi.read_bytes()
    end = wire.index(chunk) + len(chunk)
    prefix = [sys.executable, Path(__file__).with_name("file.py"), "--library", library]
    def exchange(command, data, rest, expected):
        with subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE) as proc:
            try:
                proc.stdin.write(data)
                proc.stdin.flush()
                output = bytearray()
                deadline = time.monotonic() + 8
                while expected not in output:
                    wait = max(0, deadline - time.monotonic())
                    if not select.select([proc.stdout], [], [], wait)[0]:
                        raise AssertionError("no complete frame before producer EOF")
                    b = os.read(proc.stdout.fileno(), 65536)
                    if not b:
                        raise AssertionError(proc.stderr.read())
                    output += b
                assert proc.poll() is None
                tail, stderr = proc.communicate(rest, timeout=8)
                assert proc.returncode == 0, stderr
                return bytes(output), bytes(output) + tail
            finally:
                if proc.poll() is None:
                    proc.kill()
    early_raw, decoded = exchange([*prefix, "decode"], wire[:end], wire[end:], frames[0])
    assert early_raw == frames[0] and decoded == b"".join(frames)
    early_avi, encoded = exchange([*prefix, "encode", "--width", str(dec.width), "--height", str(dec.height),
                                  "--grid", "2", "2", "--coder", "range_tab", "--context", "1", "--gop", "2",
                                  "--rate", "7"], frames[0], b"".join(frames[1:]), chunk)
    assert early_avi.startswith(b"RIFF")
    assert media([stock, "-v", "error", "-threads", "1", "-i", "pipe:0", "-f", "rawvideo", "-pix_fmt", "yuv420p",
                  "pipe:1"], encoded).stdout == decoded
    return {"decoded_before_input_eof": len(early_raw), "first_checked_packet_bytes": len(first),
            "streamed_header_and_packet_bytes": len(early_avi), "stock_decoded_pipe_bytes": len(decoded)}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", required=True, type=Path)
    p.add_argument("--library", required=True, type=Path)
    p.add_argument("--mutant", type=Path)
    p.add_argument("--report", required=True, type=Path)
    args = p.parse_args()
    stock = args.stock.resolve()
    native = Native(args.library)
    version = media([stock, "-version"]).stdout.decode().splitlines()[:3]
    if not version[0].startswith("ffmpeg version 8.1.1 "):
        raise ValueError(version)
    cases = [(fmt, 33, 25, coder, ctx, 4, 1, 2)
             for fmt in ("yuv420p", "yuv444p", "yuv420p10le", "yuv444p10le")
             for coder in range(3) for ctx in range(2)]
    cases += [(fmt, 48, 36, i % 3, i % 2, (1,4,6)[i % 3], i % 2, (1,3,5)[i % 3])
              for i, fmt in enumerate(("yuva420p", "yuva422p", "yuva444p", "yuv440p", "yuv411p", "yuv410p",
                 "yuv420p9le", "yuv422p12le", "yuv444p14le", "yuv420p16le", "yuva444p9le", "yuva422p10le",
                 "yuva444p12le", "yuva420p16le", "yuv440p10le", "yuv440p12le"))]
    cases += [("yuv422p", 48, 36, 1, 1, 4, 1, 3, field) for field in (1, 2, 3)]
    rows = []
    with tempfile.TemporaryDirectory() as tmp:
        for c in cases:
            row, sample = run_case(stock, native, Path(tmp), *c)
            rows.append(row)
            if c == ("yuv420p", 33, 25, 2, 1, 4, 1, 2):
                bad = failures(native, Native(args.mutant) if args.mutant else None, sample, stock, Path(tmp), args.library)
                streamed = stream_before_eof(stock, native, Path(tmp), sample, args.library)
        trained = trained_case(stock, native, Path(tmp))
    result = {"upstream": PIN, "ffmpeg": version, "host": platform.uname().machine, "cases": rows, "two_pass": trained, "before_eof": streamed, "errors": bad}
    args.report.write_text(json.dumps(result, indent=2) + "\n")
    print(f"{len(rows)} profiles, {sum(r['frames'] for r in rows)} frames")
