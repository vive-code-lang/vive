"""Compare decoded HEVC planes, public HDR metadata and Dolby RPU state to stock."""
import argparse
import json
from pathlib import Path
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
SAMPLES = ("mov/dovi-p5.mp4", "mov/dovi-p7.mp4", "mov/dovi-p7-hvce.mp4",
           "mov/dovi-p81.mp4", "hevc/dv84.mov")


def public(build, sample):
    probe = subprocess.run([build / "ffprobe", "-v", "error", "-threads", "4", "-select_streams", "v:0",
                            "-show_frames", "-show_entries", "frame=side_data_list", "-of", "json", sample],
                           check=True, capture_output=True)
    decode = subprocess.run([build / "ffmpeg", "-v", "error", "-threads", "4", "-i", sample, "-map", "0:v:0",
                             "-fps_mode", "passthrough", "-f", "framemd5", "-"], check=True, capture_output=True)
    return json.loads(probe.stdout)["frames"], decode.stdout, probe.stderr, decode.stderr


def rpus(build, sample):
    locations = subprocess.check_output([build / "ffprobe", "-v", "error", "-select_streams", "v:0",
                                        "-show_packets", "-show_entries", "packet=pos,size", "-of", "json", sample])
    with sample.open("rb") as data:
        for packet in json.loads(locations)["packets"]:
            data.seek(int(packet["pos"]))
            payload = data.read(int(packet["size"]))
            offset = 0
            while offset < len(payload):
                size = int.from_bytes(payload[offset:offset + 4], "big")
                start = offset + 4
                offset = start + size
                if size < 2 or offset > len(payload):
                    raise ValueError(f"{sample} has an unexpected HEVC NAL length {size}")
                if (payload[start] >> 1) & 63 == 62:
                    yield payload[start + 2:offset].replace(b"\0\0\x03", b"\0\0")


def emdf(payload):
    size = len(payload)
    prefix = f"{0x1be6841:027b}"
    if size > 255:
        prefix += f"{(size >> 8) - 1:08b}1"
    bits = prefix + f"{size & 255:08b}0" + "".join(f"{octet:08b}" for octet in payload) + f"{0x400:017b}"
    octets = (len(bits) + 7) // 8
    return int(bits.ljust(octets * 8, "0"), 2).to_bytes(octets, "big")


def scenarios(corpus):
    cases = []

    def add(name, data, *, reset=True, profile=0, compression=0, flags=9):
        cases.append((name, struct.pack(">BBBIH", reset, profile, compression, flags, len(data)) + data))

    for sample, inputs in corpus.items():
        for i, data in enumerate(inputs):
            add(f"{sample}/reuse/{i}", data, reset=i == 0)
        if not inputs:
            continue
        full = inputs[0]
        packed = emdf(full[1:])
        add(f"{sample}/AV1", packed, profile=10)
        for size in range(len(full)):
            add(f"{sample}/trunc/{size}", full[:size])
        for i in range(0, len(full) * 8, 3):
            mutated = bytearray(full)
            mutated[i // 8] ^= 1 << (i % 8)
            add(f"{sample}/flip/{i}", mutated)
        for size in (4, 5, 6, 8, len(packed) - 3, len(packed) - 1):
            add(f"{sample}/AV1-trunc/{size}", packed[:size], profile=10)
        for i in (0, 3, 4, len(packed) - 3, len(packed) - 2, len(packed) - 1):
            mutated = bytearray(packed)
            mutated[i] ^= 0x10
            add(f"{sample}/AV1-flip/{i}", mutated, profile=10)
        for flags in (0, 1, 9, 0x10000, 0x20000):
            for profile in (0, 4, 5, 7, 8):
                add(f"{sample}/flags/{flags}/{profile}", full, profile=profile, compression=1, flags=flags)
    return cases


def state(stock, vive, cases):
    payload = b"".join(record for _, record in cases)
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        logs = []
        for name, build in (("stock", stock), ("vive", vive)):
            subprocess.run(["make", "-f", "Makefile", "-f", HERE / "tests/client.mk", "dovi-packet-client"],
                           cwd=build, check=True, stdout=subprocess.DEVNULL)
            with (tmp / name).open("wb") as output:
                result = subprocess.run([build / "dovi-packet-client"], input=payload, stdout=output,
                                        stderr=subprocess.PIPE, check=True)
                logs.append(result.stderr)
        accepted = 0
        with (tmp / "stock").open("rb") as a, (tmp / "vive").open("rb") as b:
            for name, _ in cases:
                records = [file.read(struct.unpack("=I", file.read(4))[0]) for file in (a, b)]
                if records[0] != records[1]:
                    raise AssertionError(f"{name}: DOVI state or status differs")
                accepted += records[0][:4] == bytes(4)
            assert a.read(1) == b.read(1) == b""
        if logs[0] != logs[1]:
            raise AssertionError("Dolby parser diagnostics differ")
    return accepted


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "samples"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    stock, vive, samples = (p.resolve() for p in (args.stock, args.vive, args.samples))
    corpus, results = {}, {}
    for name in SAMPLES:
        sample = samples / name
        baseline, checked = (public(build, sample) for build in (stock, vive))
        if baseline != checked:
            raise AssertionError(f"{name}: decoded frame metadata, planes or diagnostics differ")
        frames = checked[0]
        dolby = sum(any(entry["side_data_type"] == "Dolby Vision Metadata"
                        for entry in frame.get("side_data_list", ())) for frame in frames)
        corpus[name] = list(rpus(stock, sample))
        results[name] = {"frames": len(frames), "metadata": dolby, "rpus": len(corpus[name])}
    cases = scenarios(corpus)
    accepted = state(stock, vive, cases)
    print(json.dumps({"streams": results, "packet_histories": len(cases), "accepted": accepted,
                      "refused": len(cases) - accepted}, indent=2))


if __name__ == "__main__":
    main()
