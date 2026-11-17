"""Compare registered VIMA decoding, packet ownership and the upstream FATE stream."""
import argparse
import io
import json
from pathlib import Path
import random
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link


def packet(samples, hints, payload, extended=False):
    header = b"\xff\xff\xff\xffhint" if extended else b""
    header += struct.pack(">I", samples)
    for hint, seed in hints:
        header += struct.pack(">Bh", hint, seed)
    return header + payload


def fixtures():
    rng = random.Random(1938)
    cases = []
    # The same context repeatedly changes layouts. Small packets exercise the
    # safe reader's zero-filled tail, including incomplete absolute escapes.
    for index in range(89):
        for stereo in (False, True):
            hints = [(255 - index if stereo else index, 32760 - 720 * index)]
            if stereo:
                hints.append(((index * 19) & 255, -18474))
            data = packet(73, hints, rng.randbytes(174), index % 2)
            cases.append((data, 2 if index == 44 else 0, 73, len(hints)))
    for seed in (0, 1, 32767, 32768, 65535):
        for index in (0, 44, 88, 192):
            for hints in ([(22, 302)], [(230, 121), (76, -78)]):
                data = packet(32, hints, b"IMA4" + struct.pack("<HB", seed, index) +
                              bytes(range(0, 256, 17)), index == 88)
                cases.append((data, 0, 32, len(hints)))
    # Explicit signed raw escape, positive and negative delta, silence.
    codes = "0111" + format(0x800a, "016b") + "1111" + format(0x7ff7, "016b") + "0010" + "1010" + "0000"
    payload = int(codes.ljust(56, "0"), 2).to_bytes(7, "big")
    cases.append((packet(5, [(0, 0)], payload), 0, 5, 1))
    for hints in ([(88, 24003)], [(167, 31000), (255, -31000)]):
        cases.append((packet(25, hints, b"\xff" * (9 - len(hints) * 3)), 0, 25, len(hints)))
        cases.append((packet(16, hints, b"IMA4" + b"\x01\x02", True), 0, 16, len(hints)))
    cases.extend([(b"123456789012", 0, None, None),
                  (packet(27, [(0, 0)], bytes(6)), 0, None, None),
                  (packet(0, [(244, 0), (7, 0)], bytes(3)), 0, None, None),
                  (packet(1, [(255, 0), (1, 0)], bytes(4)), 1, None, None),
                  (b"\xff\xff\xff\xff" + bytes(4) + struct.pack(">I", 24) + b"\xff", 0, 24, 2),
                  (packet(3, [(10, 1024)], bytes(8)), 2, 3, 1)])
    return cases


def frames(build, out, cases):
    command = client_link(build)
    command[command.index("ffprobe_g")] = str(out / "packets")
    command[1:1] = ["-I", str(build), "-I", str(build / "src"), str(HERE / "packets.c")]
    subprocess.run(command, cwd=build, check=True)
    data = b"".join(struct.pack("<BI", flags, len(pkt)) + pkt for pkt, flags, _, _ in cases)
    run = subprocess.run([out / "packets"], input=data, capture_output=True, check=True)
    (out / "packets.bin").write_bytes(run.stdout)
    (out / "packets.log").write_bytes(run.stderr)
    stream = io.BytesIO(run.stdout)
    def words(n):
        return struct.unpack("<" + "i" * n, stream.read(4 * n))
    first = None
    for i, (_, _, samples, channels) in enumerate(cases):
        send, receive, layout = words(3)
        if samples is None:
            if receive >= 0 or send >= 0:
                raise ValueError(f"packet {i} unexpectedly succeeded: {send} {receive}")
            continue
        meta = words(4)
        if (send, receive, layout, *meta[:3]) != (0, 0, channels, channels, samples, i):
            raise ValueError(f"packet {i}: {send} {receive} {layout} {meta}")
        pcm = stream.read(samples * channels * 2)
        if i == 0:
            first = meta, pcm
    drain, eof = words(2)
    held = words(4), stream.read()
    if drain or eof >= 0 or held != first:
        raise ValueError("drain or retained frame mismatch")
    return run.stdout


def qualify(stock, vive, out, sample):
    cases = fixtures()
    records = {}
    for name, build in (("stock", stock), ("vive", vive)):
        dest = out / name
        dest.mkdir(parents=True, exist_ok=True)
        records[name] = frames(build, dest, cases)
        if sample:
            for transport, path, data in (("file", str(sample), None), ("pipe", "pipe:0", sample.read_bytes())):
                pcm = subprocess.check_output([build / "ffmpeg", "-v", "error", "-nostdin", "-i",
                                               path, "-map", "0:a:0", "-c:a", "pcm_s16le",
                                               "-f", "s16le", "pipe:1"], input=data)
                (dest / (transport + ".s16le")).write_bytes(pcm)
                if not pcm or pcm != (out / "stock/file.s16le").read_bytes():
                    raise ValueError(f"{name} {transport} Ronin PCM differs")
    if records["stock"] != records["vive"]:
        for i, pair in enumerate(zip(records["stock"], records["vive"])):
            if pair[0] != pair[1]:
                raise ValueError(f"registered packet output differs at byte {i}")
        raise ValueError("registered packet output lengths differ")
    report = {"decoder": "adpcm_vima", "packets": len(cases),
              "frames": sum(samples is not None for _, _, samples, _ in cases),
              "transcript_bytes": len(records["stock"])}
    if sample:
        report.update(sample=sample.name, pcm_bytes=(out / "stock/file.s16le").stat().st_size)
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("stock", "vive", "out"):
        parser.add_argument("--" + key, type=Path, required=True)
    parser.add_argument("--sample", type=Path, help="FATE smush/ronin_part.znm")
    args = parser.parse_args()
    result = qualify(args.stock.resolve(), args.vive.resolve(), args.out.resolve(), args.sample)
    (args.out / "results.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result))
