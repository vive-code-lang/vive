"""Fixtures and command lines shared by the audio differential and timing runs."""

import struct
import subprocess
from pathlib import Path

from reference import CACHE, RELEASE, REVISION

REFERENCE = CACHE / "build/ffmpeg"
VIVE = CACHE / "vive/vive-ffmpeg"
RAW = ("s16le", "mulaw", "alaw")
CODEC = {fmt: "pcm_" + fmt for fmt in RAW}
PCM_DOMAIN = struct.pack("<65536h", *range(-32768, 32768))
CODE_DOMAIN = bytes(range(256))


def command(program, implementation, infmt, source, outfmt, dest, *, rate=8000,
            channels=1, out_codec=None):
    args = [str(program)]
    if implementation == "ffmpeg":
        args += ["-nostdin", "-hide_banner", "-loglevel", "error", "-y",
                 "-filter_threads", "1", "-threads", "1"]
        # FFmpeg 8.1.1 expands "-" to the optional fd: protocol. Use its
        # explicit pipe endpoints; the standalone port accepts the usual "-".
        source = "pipe:0" if source == "-" else source
        dest = "pipe:1" if dest == "-" else dest
    args += ["-f", infmt]
    if infmt != "wav" and rate is not None:
        args += ["-ar", str(rate), "-ac", str(channels)]
    args += ["-i", str(source)]
    if implementation == "ffmpeg":
        args += ["-map", "0:a:0", "-threads", "1"]
    args += ["-f", outfmt]
    if out_codec:
        args += ["-c:a", out_codec]
    return args + [str(dest)]


def execute(args, stdin=None):
    p = subprocess.run(args, input=stdin, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if p.returncode:
        raise RuntimeError(f"{args}: exit {p.returncode}: {p.stderr.decode(errors='replace').strip()}")
    return p.stdout


def verify_reference(binary):
    banner = execute([str(binary), "-version"]).decode().splitlines()
    if not banner[0].startswith(f"ffmpeg version {RELEASE} "):
        raise ValueError(f"expected pinned FFmpeg {RELEASE}; got {banner[0]}")
    return banner


def compare_bytes(label, got, want):
    if got == want:
        return
    at = next((i for i, (a, b) in enumerate(zip(got, want)) if a != b),
              min(len(got), len(want)))
    raise AssertionError(f"{label}: difference at byte {at} / lengths {len(got)}, {len(want)}: "
                         f"Vive={got[at:at+12].hex(' ')}, FFmpeg={want[at:at+12].hex(' ')}")


def chunk(name, payload):
    return name + struct.pack("<I", len(payload)) + payload + (b"\0" if len(payload) & 1 else b"")


def riff(chunks):
    body = b"WAVE" + b"".join(chunk(name, data) for name, data in chunks)
    return b"RIFF" + struct.pack("<I", len(body)) + body


def chunks(wav):
    if wav[:4] != b"RIFF" or wav[8:12] != b"WAVE" or struct.unpack_from("<I", wav, 4)[0] != len(wav) - 8:
        raise ValueError("expected one complete seekable RIFF/WAVE file")
    at, items = 12, []
    while at != len(wav):
        if at + 8 > len(wav):
            raise ValueError("incomplete RIFF chunk header")
        n = struct.unpack_from("<I", wav, at + 4)[0]
        end = at + 8 + n
        if end + (n & 1) > len(wav):
            raise ValueError("incomplete RIFF payload or pad")
        items.append((wav[at:at+4], wav[at+8:end]))
        at = end + (n & 1)
    return items


def reference_wav(reference, folder, fmt, source, *, rate=8000, channels=1):
    # Use a seekable file: FFmpeg puts unknown RIFF/data sizes in a pipe header.
    path = Path(folder) / "reference.wav"
    execute(command(reference, "ffmpeg", fmt, "-", "wav", path, rate=rate,
                    channels=channels, out_codec=CODEC[fmt]), source)
    return path.read_bytes()


def format_fields(tag=1, channels=1, rate=8000, bits=16):
    align = channels * (bits // 8)
    return struct.pack("<HHIIHH", tag, channels, rate, rate * align, align, bits)


def repeated(block, nbytes):
    copies, tail = divmod(nbytes, len(block))
    return block * copies + block[:tail]


def bench_input(fmt, frames):
    # Both bytes of PCM and every law code vary. Each period traverses the full
    # domain in a non-monotone order, and is identical for both executables.
    if fmt == "s16le":
        block = struct.pack("<65536H", *((i * 40503 + 17) & 65535 for i in range(65536)))
        return repeated(block, 2 * frames)
    return repeated(bytes((i * 181 + 17) & 255 for i in range(256)), frames)
