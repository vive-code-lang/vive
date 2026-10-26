#!/usr/bin/env python3
"""Compare the real stock/substituted FFmpeg codec paths, including their error edges."""
import argparse
import os
from pathlib import Path
import shlex
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CACHE = HERE.parents[2] / ".research-cache/ffmpeg"

FATE = [
    "fate-acodec-pcm-alaw", "fate-acodec-pcm-mulaw",
    "fate-lavf-al", "fate-lavf-ul", "fate-seek-acodec-pcm-alaw", "fate-seek-acodec-pcm-mulaw",
]


def ffmpeg(executable, src, dst, channels, data, *, probe=None):
    codec = {"alaw": "pcm_alaw", "mulaw": "pcm_mulaw", "s16le": "pcm_s16le"}
    cmd = [str(executable), "-nostdin", "-hide_banner", "-loglevel", "error", "-xerror",
           "-f", src, "-ar", "8000", "-ac", str(channels), "-c:a", codec[src], "-i", "pipe:0",
           "-c:a", codec[dst], "-f", dst, "pipe:1"]
    env = dict(os.environ, VIVE_G711_PROBE=probe) if probe else None
    return subprocess.run(cmd, input=data, capture_output=True, env=env)


def differential(stock, vive):
    for channels in (1, 2):
        pcm = b"".join(struct.pack("<h", ((i + c * 32767) & 65535) - 32768)
                       for i in range(65536) for c in range(channels))
        codes = bytes((i + 113 * c) & 255 for i in range(4096) for c in range(channels))
        for law in ("alaw", "mulaw"):
            for src, dst, data, size in (("s16le", law, pcm, len(pcm) // 2),
                                         (law, "s16le", codes, len(codes) * 2)):
                outputs = []
                for exe in (stock, vive):
                    run = ffmpeg(exe, src, dst, channels, data)
                    if run.returncode:
                        raise RuntimeError(f"{exe} {src}->{dst}: {run.stderr.decode()}")
                    outputs.append(run.stdout)
                if outputs[0] != outputs[1] or len(outputs[0]) != size:
                    raise ValueError(f"{src}->{dst}, {channels} channels: output differs")
    for law in ("alaw", "mulaw"):
        for packet in (bytes(1), bytes(3)):
            baseline, candidate = [ffmpeg(exe, law, "s16le", 2, packet) for exe in (stock, vive)]
            if not baseline.returncode or candidate.returncode != baseline.returncode or candidate.stdout != baseline.stdout:
                raise ValueError(f"{law}: incomplete stereo frame differs from stock")
    print("Both encoders and decoders match stock on multi-packet mono/stereo streams covering all 65,536 sample values and 256 codewords. Truncated stereo input produces the same failure and partial output.")


def negative_control(vive_build, scratch, env):
    # Relink this exact build, substituting only the four external procedures.
    # The production executable and archive are never rewritten.
    output = subprocess.check_output(["make", "-snW", "libavcodec/libavcodec.a", "V=1", "ffmpeg_g"],
                                     cwd=vive_build, env=env, text=True)
    links = [shlex.split(row) for row in output.splitlines() if "-lvive_g711" in row and " -o ffmpeg_g " in row]
    if len(links) != 1:
        raise RuntimeError("Could not identify the unstripped FFmpeg link command")
    linker = links[0]
    obj = scratch / "refusal.o"
    subprocess.run([linker[0], "-std=c11", "-I", str(HERE), "-c", str(HERE / "refusal.c"),
                    "-o", str(obj)], check=True)
    exe = scratch / "ffmpeg-refusal"
    linker[linker.index("ffmpeg_g")] = str(exe)
    linker[linker.index("-lvive_g711")] = str(obj)
    subprocess.run(linker, cwd=vive_build, env=env, check=True)
    for law in ("alaw", "mulaw"):
        for src, dst, name in (("s16le", law, "encode"), (law, "s16le", "decode")):
            for mode in ("refuse", "short"):
                run = ffmpeg(exe, src, dst, 1, bytes(128), probe=mode)
                marker = f"Vive G.711 probe {name}_{law} {mode}".encode()
                if not run.returncode or run.stdout or marker not in run.stderr:
                    raise ValueError(f"FFmpeg did not propagate {name}_{law} {mode}: {run.stderr!r}")
    print("All four real FFmpeg call sites propagate Vive refusal and short writes as CLI errors.")


def check(root, fate):
    env = dict(os.environ, GIT_CEILING_DIRECTORIES=str(root))
    if fate:
        for mode in ("stock", "vive"):
            cwd = root / mode
            if cwd.is_symlink():
                # A candidate can point to a previously checked, read-only stock build.
                for target in FATE:
                    name = target.removeprefix("fate-")
                    report = cwd / "tests/data/fate" / (name + ".rep")
                    if report.read_text().split(":")[:2] != [name, "0"]:
                        raise ValueError(f"Linked {mode} build did not pass {target}")
                print(f"Reused {len(FATE)} passing FATE receipts from {cwd.resolve()}.")
                continue
            enabled = subprocess.check_output(["make", "-s", "fate-list"], cwd=cwd, env=env, text=True).splitlines()
            missing = set(FATE) - set(enabled)
            if missing:
                raise RuntimeError(f"{mode} does not enable FATE cases {sorted(missing)}")
            subprocess.run(["make", "-j4", *FATE], cwd=cwd, env=env, check=True)
        for fixture in ("fate/acodec-pcm-alaw.wav", "fate/acodec-pcm-mulaw.wav",
                        "lavf/lavf.al", "lavf/lavf.ul"):
            path = Path("tests/data") / fixture
            if (root / "stock" / path).read_bytes() != (root / "vive" / path).read_bytes():
                raise ValueError(f"FATE fixture differs: {fixture}")
        print("The six G.711 FATE cases passed on both builds. All four encoded fixture files match byte-for-byte.")
    differential(root / "stock/ffmpeg", root / "vive/ffmpeg")
    with tempfile.TemporaryDirectory(prefix="vive-ffmpeg-failure-") as temp:
        scratch = Path(temp)
        negative_control(root / "vive", scratch, env)
        endian = scratch / "endian"
        subprocess.run(["cc", "-std=c11", "-O2", "-I", str(HERE), "-I", str(root / "src-vive"),
                        "-I", str(root / "vive"), str(HERE / "endian.c"),
                        str(root / "link/libvive_g711.a"), "-o", str(endian)], check=True)
        subprocess.run([str(endian)], check=True)
        print("The big-endian adapter branch matches S16LE exports across chunk boundaries.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, default=CACHE / "vive-substitution")
    p.add_argument("--fate", action="store_true")
    args = p.parse_args()
    check(args.out.resolve(), args.fate)
