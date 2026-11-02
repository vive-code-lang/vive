"""Bounded instances of the recorded FFmpeg 8.1.1 media commands."""
from dataclasses import dataclass
from pathlib import Path
import struct

COMMON = ["-nostdin", "-v", "error", "-y", "-threads", "1"]


@dataclass(frozen=True)
class Fixture:
    name: str
    args: list
    expected: bytes | None
    decoded: bytes | None = None


def audio_input(path, fmt="s16le", channels=2):
    return ["-f", fmt, "-ar", "48000", "-ac", str(channels), "-i", path]


def audio_output(codec="pcm_s16le", fmt="s16le"):
    return ["-threads", "1", "-c:a", codec, "-f", fmt]


def fifo(folder: Path):
    frames, loop, repeats = 4099, 2051, 2
    pcm = b"".join(struct.pack("<h", (i * 1537 + (i % 2) * 719 + 497) % 65536 - 32768) for i in range(frames * 2))
    path = folder / "loop.s16le"
    path.write_bytes(pcm)
    floats = b"".join(struct.pack("<f", x / 32768) for x, in struct.iter_unpack("<h", pcm))
    left, right, mixed = (bytearray() for _ in range(3))
    for i in range(frames):
        al, ar = (i * 1537 + 449) % 24577 - 12288, (i * 811 + 1159) % 24577 - 12288
        bl, br = (i * 97 + 7001) % 20481 - 10240, (i * 983 + 57) % 20481 - 10240
        for dst, l, r in ((left, al, ar), (right, bl, br), (mixed, al + bl, ar + br)):
            dst.extend(struct.pack("<hh", l, r))
    a, b = folder / "a.s16le", folder / "b.s16le"
    a.write_bytes(left)
    b.write_bytes(right)
    jobs = []
    for name, typ, width, image, quantum, codec, fmt in (
        ("packed", "flt", 4, pcm, 97, "pcm_s16le", "s16le"),
        ("planar", "fltp", 8, floats, 1024, "pcm_f32le", "f32le"),
    ):
        chain = (["aformat=sample_fmts=fltp"] if name == "planar" else []) + [
            f"asetnsamples=n={quantum}:p=0", f"aloop=loop={repeats}:size={loop}:start=0"]
        args = [*COMMON, "-filter_threads", "1", *audio_input(path), "-af", ",".join(chain), *audio_output(codec, fmt)]
        jobs.append(Fixture(name + "-aloop", args, image[:loop * width] * repeats + image))
        graph = (f"[0:a]aformat=sample_fmts={typ},asetnsamples=n=257:p=0[a];"
                 f"[1:a]aformat=sample_fmts={typ},asetnsamples=n=509:p=0[b];[a][b]amix=inputs=2:normalize=0[m]")
        args = [*COMMON, *audio_input(a), "-threads", "1", *audio_input(b), "-filter_complex_threads", "1",
                "-filter_complex", graph, "-map", "[m]", "-threads", "1", "-c:a", "flac", "-sample_fmt", "s16",
                "-compression_level", "5", "-f", "flac"]
        jobs.append(Fixture(name + "-amix-flac", args, None, bytes(mixed)))
    return jobs


def lifetime(folder: Path, *, pool=False):
    width, height, frames, samples = 65, 33, 19, 8191
    pixels = bytes((17 * x + 41 * y + 7 * i + (i % 5) * x) & 255
                   for i in range(frames) for y in range(height) for x in range(width))
    video = folder / "gray.raw"
    video.write_bytes(pixels)
    image = bytearray()
    for i in range(frames):
        frame = pixels[i * width * height:(i + 1) * width * height]
        image.extend(frame)
        for y in range(height):
            image.extend(frame[y * width:(y + 1) * width][::-1])
    args = [*COMMON, "-f", "rawvideo", "-pixel_format", "gray", "-video_size", "65x33", "-framerate", "30",
            "-i", video, "-filter_complex_threads", "1", "-filter_complex",
            "[0:v]split[one][two];[two]hflip[flip];[one][flip]vstack=inputs=2[out]", "-map", "[out]",
            "-threads", "1", "-c:v", "rawvideo", "-pix_fmt", "gray", "-f", "rawvideo"]
    video_job = Fixture("split-flip-stack", args, bytes(image))
    values = [(i * 157 + 31) % 24577 - 12288 for i in range(samples)]
    audio = folder / "mono.s16le"
    audio.write_bytes(struct.pack(f"<{samples}h", *values))
    base = [*COMMON, *audio_input(audio, channels=1)]
    if pool:
        args = [*base, "-filter_threads", "1", "-af", "asetnsamples=n=97:p=0,areverse,asetnsamples=n=61:p=0"]
        return [video_job, Fixture("reverse-reblock", args + audio_output(), struct.pack(f"<{samples}h", *reversed(values)))]
    args = [*base, "-filter_complex_threads", "1", "-filter_complex", "[0:a]asplit[a][b];[a][b]amerge=inputs=2[out]", "-map", "[out]"]
    return [video_job, Fixture("split-merge", args + audio_output(), b"".join(struct.pack("<hh", x, x) for x in values))]


def channels(folder: Path):
    frames = 4096
    left = [(i * 307 + 11) % 24577 - 12288 for i in range(frames)]
    right = [(i * 271 + 29) % 20481 - 10240 for i in range(frames)]
    path = folder / "channels.s16le"
    path.write_bytes(b"".join(struct.pack("<hh", l, r) for l, r in zip(left, right)))
    expected = b"".join(struct.pack("<hh", r, l) for l, r in zip(left, right))
    args = [*COMMON, "-filter_threads", "1", "-f", "s16le", "-ar", "48000", "-ch_layout", "stereo", "-i", path,
            "-af", "channelmap=map=FR-FL|FL-FR:channel_layout=stereo", *audio_output()]
    return [Fixture("symbolic-channelmap", args, expected)]


def samples(folder: Path):
    frames = 4099
    packed = bytes((i * 73 + i // 13 + 29) & 255 for i in range(2 * frames))
    p = folder / "stereo.u8"
    p.write_bytes(packed)
    jobs = []
    for name, fmt in (("packed-pad", "u8"), ("planar-pad", "u8p")):
        args = [*COMMON, "-filter_threads", "1", *audio_input(p, "u8"), "-af", f"aformat=sample_fmts={fmt},apad=pad_len={frames}",
                *audio_output("pcm_u8", "u8")]
        jobs.append(Fixture(name, args, packed + b"\x80" * (2 * frames)))
    signed = folder / "stereo.s16le"
    signed.write_bytes(b"".join(struct.pack("<hh", (i * 1537 + 449) % 24577 - 12288,
                                            (i * 811 + 1159) % 24577 - 12288) for i in range(frames)))
    args = [*COMMON, "-filter_threads", "1", *audio_input(signed), "-af", "aresample=32000:osf=s32p,aresample=48000:osf=s16",
            *audio_output()]
    jobs.append(Fixture("packed-planar-rate", args, None))
    return jobs


FIXTURES = {"fifo": fifo, "buffer": lifetime, "frame-pool": lambda folder: lifetime(folder, pool=True),
            "channels": channels, "samplefmt": samples}
