"""Compare stock and checked registered ADX codecs and parser."""
import argparse
import json
from pathlib import Path
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link


def run_arm(build, out, cc):
    out.mkdir(parents=True, exist_ok=True)
    fate = "acodec-adpcm-adx"
    subprocess.run(["make", "fate-" + fate], cwd=build, check=True)
    receipt = (build / "tests/data/fate" / (fate + ".rep")).read_text().strip()
    if receipt != fate + ":0::":
        raise ValueError(receipt)
    cmd = client_link(build)
    cmd[cmd.index("ffprobe_g")] = str(out / "packets")
    cmd[0:1] = [cc, "-I", str(build), "-I", str(build.parent / ("src-" + build.name)),
                str(HERE / "packets.c")]
    subprocess.run(cmd, cwd=build, check=True)
    data = {"packets.bin": subprocess.check_output([out / "packets"])}
    ffmpeg = [build / "ffmpeg", "-v", "error", "-nostdin", "-y"]
    for channels in (1, 2):
        for rate in (8000, 44100, 96000):
            prefix = f"{channels}ch-{rate}"
            # Include a silent block, full-scale transitions and a partially filled final frame.
            samples = [0 if i < 32 else ((i * 25173 + c * 17431 + i * i * (c + 3))
                       % 65536) - 32768 for i in range(197) for c in range(channels)]
            pcm = struct.pack("<" + "h" * len(samples), *samples)
            encode = [*ffmpeg, "-f", "s16le", "-ar", str(rate), "-ac", str(channels),
                      "-i", "pipe:0", "-c:a", "adpcm_adx", "-f", "adx"]
            path = out / (prefix + ".adx")
            subprocess.run([*encode, path], input=pcm, check=True)
            for transport, stream in (("file", path.read_bytes()),
                                      ("pipe", subprocess.check_output([*encode, "pipe:1"], input=pcm))):
                if len(stream) != 36 + 7 * 18 * channels + 18 or stream[30:36] != b"(c)CRI":
                    raise ValueError(f"invalid encoder packet sequence in {prefix}-{transport}")
                if stream[-18:] != bytes.fromhex("8001000e") + bytes(14):
                    raise ValueError(f"wrong end marker in {prefix}-{transport}")
                data[f"{prefix}-{transport}.adx"] = stream
                decode = [*ffmpeg, "-f", "adx", "-i", path if transport == "file" else "pipe:0",
                          "-c:a", "pcm_s16le", "-f", "s16le", "pipe:1"]
                decoded = subprocess.check_output(decode, input=None if transport == "file" else stream)
                if len(decoded) != 224 * channels * 2:
                    raise ValueError(f"wrong PCM extent in {prefix}-{transport}: {len(decoded)}")
                data[f"{prefix}-{transport}.pcm"] = decoded
    for name, payload in data.items():
        (out / name).write_bytes(payload)
    return data, receipt


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", required=True, type=Path)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--cc", default="clang")
    args = parser.parse_args()
    result = {}
    for arm in ("stock", "vive"):
        outputs, result[arm] = run_arm((args.build / arm).resolve(), (args.out / arm).resolve(), args.cc)
        if arm == "stock":
            reference = outputs
        elif outputs != reference:
            raise ValueError([name for name, value in outputs.items() if reference[name] != value])
    result["matching_bytes"] = {name: len(value) for name, value in outputs.items()}
    (args.out / "results.json").write_text(json.dumps(result, indent=2) + "\n")
