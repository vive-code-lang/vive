"""Compare registered CVG metadata, packet timing, seeking and muxed bytes with FFmpeg 8.1.1."""
import argparse
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avformat.game_audio.check import readout
from avformat.psx.check import callback_clients, compare, frames
from upstream.avclient import client_link


def cvg(payload, loop, reverb):
    header = struct.pack("<III", len(payload) + 8, loop, reverb)
    return header + payload + struct.pack("<I", (sum(header) + sum(payload)) & 0xffffffff)


def named_sound(size, loop, reverb, checksum):
    blocks = (size - 8) // 16
    header = struct.pack("<III", size, loop, reverb)
    each, remainder = divmod(checksum - sum(header) - 8 * blocks, blocks * 14)
    body = b"".join(bytes([8, 0]) + bytes(each + (block * 14 + i < remainder) for i in range(14))
                    for block in range(blocks))
    wire = cvg(body, loop, reverb)
    assert struct.unpack_from("<I", wire, len(wire) - 4)[0] == checksum
    return wire


def check(products, stock_sdk, directory):
    clients = callback_clients((stock_sdk, products[1]), directory)
    overrides = [
        ("CRYS.CVG", 23592, 0, 1, 2495499, 88200), ("redcry88.cvg", 38280, 0, 1, 4134848, 88200),
        ("DANLOOP1.CVG", 54744, 1, 0, 5684641, 37800), ("PiCkUp88.CvG", 12904, 0, 1, 1348091, 48000),
        ("SeLeCt1.CvG", 5080, 0, 1, 549987, 44100),
    ]
    inputs = [(name, named_sound(size, loop, reverb, checksum), rate) for name, size, loop, reverb, checksum, rate
              in overrides]
    inputs += [(f"blocks-{n}.cvg", cvg(frames(n), n % 2, 1), 22050) for n in (1, 32, 33, 67)]
    rows = []
    for name, wire, rate in inputs:
        path = directory / name
        path.write_bytes(wire)
        for mode in ("file", "nomem", str(len(wire) - 9)):
            code, trace, _ = compare(clients, "client", ["argo_cvg", path, mode], None)
            assert code == 0
            if mode == "file":
                assert b"probe 12 26" in trace and b"seek 0 result 0 offset 12" in trace
            elif mode == "nomem":
                assert b"header -12" in trace
        for pipe in (False, True):
            target, data = ("pipe:0", wire) if pipe else (path, None)
            fmt = "argo_cvg" if pipe else None
            code, raw, _ = compare(products, "ffprobe", readout("ffprobe", target, fmt), data)
            assert code == 0
            info = json.loads(raw)
            st = info["streams"][0]
            assert int(st["sample_rate"]) == (22050 if pipe else rate)
            assert st["tags"]["checksum"] == ("0" if pipe else str(struct.unpack_from("<I", wire, len(wire) - 4)[0]))
            assert sum(p["duration"] for p in info["packets"]) == int(st["nb_frames"]) * 28
            dec, pcm, _ = compare(products, "ffmpeg", readout("ffmpeg", target, fmt), data)
            assert dec == 0 and len(pcm) == 2 * 28 * int(st["nb_frames"])
            rows.append((name, "pipe" if pipe else "file", len(info["packets"]), len(pcm)))

    short = cvg(frames(40), 0, 1)
    malformed = (short[:8], short[:-7], short[:-20], struct.pack("<III", 4, 0, 0), cvg(frames(1), 2, 9))
    for i, wire in enumerate(malformed):
        path = directory / f"short-{i}.cvg"
        path.write_bytes(wire)
        for pipe in (False, True):
            target, data = ("pipe:0", wire) if pipe else (path, None)
            compare(products, "ffprobe", readout("ffprobe", target, "argo_cvg"), data)
            compare(products, "ffmpeg", readout("ffmpeg", target, "argo_cvg"), data)

    muxed = []
    dest = directory / "out.cvg"
    for path, skip, loop, reverb, success in (
            (directory / "blocks-67.cvg", 0, 1, 0, True), (directory / "blocks-33.cvg", 0, 0, 1, True),
            (directory / "CRYS.CVG", 0, 0, 0, False), (directory / "CRYS.CVG", 1, 1, 1, True)):
        args = ["-nostdin", "-y", "-v", "error", "-i", path, "-map", "0:a:0", "-c:a", "copy", "-f", "argo_cvg",
                "-skip_rate_check", str(skip), "-loop", str(loop), "-reverb", str(reverb)]
        outputs = []
        for build in products:
            result = subprocess.run([build / "ffmpeg", *args, dest], capture_output=True)
            outputs.append((result.returncode, dest.read_bytes() if dest.exists() else b""))
        assert outputs[0] == outputs[1] and (outputs[0][0] == 0) == success
        if success:
            assert outputs[0][1] == cvg(path.read_bytes()[12:-4], loop, reverb)
        muxed.append((path.name, skip, loop, reverb, outputs[0][0], len(outputs[0][1])))
        code, _, _ = compare(products, "ffmpeg", [*args, "pipe:1"], None)
        assert code != 0
    return {"inputs": rows, "malformed_file_pipe": 2 * len(malformed), "mux": muxed}


def size_boundary(build, directory):
    binary = directory / "cvg-size"
    command = client_link(build)
    command[command.index("ffprobe_g")] = str(binary)
    command[1:1] = [str(HERE / "size_client.c"), "-I" + str(build), "-I" + str(build / "src")]
    subprocess.run(command, cwd=build, check=True)
    return subprocess.check_output([binary], text=True).strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", required=True, type=Path)
    parser.add_argument("--stock-sdk", type=Path)
    parser.add_argument("--vive", required=True, type=Path)
    args = parser.parse_args()
    products = (args.stock.resolve(), args.vive.resolve())
    sdk = (args.stock_sdk or args.stock).resolve()
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        report = check(products, sdk, directory)
        sizes = [size_boundary(build, directory) for build in (sdk, products[1])]
        assert sizes[0] == sizes[1]
        report["size_limit"] = sizes[0]
        print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
