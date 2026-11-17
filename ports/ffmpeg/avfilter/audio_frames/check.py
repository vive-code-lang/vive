"""Compare filter output, timestamps, sample rates and refusal with upstream FFmpeg."""
import argparse
from pathlib import Path
import shlex
import struct
import subprocess
import tempfile


def raw_pcm(fmt, channels, count):
    fmt_char = {"u8": "B", "s16le": "h", "f32le": "f"}[fmt]
    values = [(i * 79 + 19) % 241 - 120 for i in range(count * channels)]
    if fmt == "u8":
        values = [v + 128 for v in values]
    elif fmt == "f32le":
        values = [v / 128 for v in values]
    return struct.pack("<" + fmt_char * len(values), *values)


def run(exe, graph, fmt, channels, dest, payload, limit=0, options=()):
    return subprocess.run(
        [exe, "-nostdin", "-v", "warning", "-filter_threads", "1", *options, "-f", fmt,
         "-ar", "48000", "-ac", str(channels), "-i", "pipe:0", "-af", graph,
         "-c:a", "pcm_" + fmt, "-enc_time_base", "filter",
         *(["-frames:a", str(limit)] if limit else []), "-f", dest, "pipe:1"],
        input=payload, capture_output=True, timeout=30)


def public_frames(exe, *, candidate):
    build = exe.resolve().parent
    config = dict(line.split("=", 1) for line in (build / "ffbuild/config.mak").read_text().splitlines()
                  if "=" in line and not line.startswith("#"))
    libs = ["avfilter", "avformat", "avcodec", "swscale", "swresample", "avutil"]
    archives = [build / ("lib" + lib) / ("lib" + lib + ".a") for lib in libs]
    flags = [flag for lib in libs for flag in shlex.split(config["EXTRALIBS-" + lib])]
    link = build.parent / "link"
    with tempfile.TemporaryDirectory() as tmp:
        driver = Path(tmp) / "public-frames"
        subprocess.run([*shlex.split(config["CC"]), Path(__file__).with_name("public_frames.c"),
                        "-I", build, "-I", build / "src", *archives, *(["-L", link] if link.is_dir() else []),
                        *flags, "-o", driver], check=True)
        subprocess.run([driver, *(["live-size"] if candidate else [])], check=True)


def check(stock, candidate):
    enabled = "asetnsamples=n=9:p=0,"
    cases = [
        ("aformat,acopy", 83, 0),
        ("aformat=r=44100|48000,acopy", 83, 0),
        ("aformat=f=u8|s16|flt|fltp:r=32000|48000:cl=mono|stereo|7.1.2,acopy", None, 0),
        ("aformat=f=s16p:r=32000:cl=stereo,acopy,aformat=r=48000", None, 0),
        # Expected counts double as a check that FFmpeg actually pads the source.
        ("asetnsamples=n=17:p=0", 83, 0),
        ("asetnsamples=n=17:p=1", 85, 0),
        (enabled + "asetnsamples=n=19:p=1:enable='between(n,1,3)'", None, 0),
        (enabled + "asendcmd=c='0.0003 asetnsamples@sz n 19;0.0007 asetnsamples@sz p 1',"
                   "asetnsamples@sz=n=7:p=0", None, 0),
        (enabled + "asetrate=24000", 83, 0),
        (enabled + "asettb=1/1000,asetpts=PTS+31,asetrate=96000", 83, 0),
        (enabled + "asettb=1/96000,asetrate=48001", 83, 0),
        (enabled + "apad=pad_len=37:packet_size=11", 120, 0),
        (enabled + "apad=whole_len=10", 83, 0),
        (enabled + "apad=whole_len=90:packet_size=4", 90, 0),
        (enabled + "apad=pad_len=1:pad_dur=0.001:packet_size=5", 131, 0),
        (enabled + "apad=whole_dur=0.003:packet_size=11", 144, 0),
        (enabled + "apad=packet_size=0", 83, 0),
        (enabled + "apad=packet_size=5", 93, 12),
        (enabled + "apad=pad_len=3:enable='gte(t,0.0003)'", 86, 0),
    ]
    compared = rows = 0
    for fmt, channels, conversion, width, silence in (
            ("u8", 2, "", 1, 128), ("s16le", 1, "", 2, 0),
            ("f32le", 10, "aformat=sample_fmts=fltp,", 4, 0)):
        data = raw_pcm(fmt, channels, 83)
        for filters, count, limit in cases:
            graph = conversion + filters
            for dest in (fmt, "framecrc"):
                baseline, actual = (run(exe, graph, fmt, channels, dest, data, limit)
                                    for exe in (stock, candidate))
                for result in (baseline, actual):
                    if result.returncode:
                        raise ValueError(f"{graph}: exit {result.returncode}: {result.stderr.decode()}")
                if actual.stdout != baseline.stdout or not actual.stdout:
                    raise ValueError(f"{fmt}, {graph}: different {dest} bytes")
                warning = b"Time base is inaccurate"
                if actual.stderr.count(warning) != baseline.stderr.count(warning):
                    raise ValueError(f"{fmt}, {graph}: clock precision warning mismatch")
                if dest == "framecrc":
                    frames = [line for line in actual.stdout.splitlines() if line.startswith(b"0,")]
                    if not frames:
                        raise ValueError(f"{fmt}, {graph}: missing recorded frames")
                    rows += len(frames)
                elif count is not None:
                    expected = data + bytes([silence]) * (count - 83) * channels * width
                    if actual.stdout != expected:
                        raise ValueError(f"{fmt}, {graph}: incorrect sample data or silence")
                compared += 1
    data = raw_pcm("s16le", 1, 9)
    failures = [
        ("apad=whole_len=9:pad_len=2", (), 0, b"Both whole and pad length"),
        ("asetrate=0", (), 0, b"out of range"),
        ("asetnsamples=0", (), 0, b"out of range"),
        ("aformat=f=dbl", ("-noauto_conversion_filters",), 0, b"formats"),
        ("aformat=sample_fmts=invalid", (), 0, b"invalid"),
        ("asetnsamples=n=1000000:p=1", ("-max_alloc", "131072"), 0, b"Cannot allocate memory"),
        ("apad=pad_len=1000000:packet_size=1000000", ("-max_alloc", "131072"), len(data),
         b"Cannot allocate memory"),
    ]
    for graph, options, delivered, message in failures:
        baseline, actual = (run(exe, graph, "s16le", 1, "s16le", data, options=options)
                            for exe in (stock, candidate))
        if (baseline.returncode == 0 or actual.returncode != baseline.returncode or
                actual.stdout != baseline.stdout or len(actual.stdout) != delivered or
                not all(message in result.stderr for result in (baseline, actual))):
            raise ValueError(f"{graph}: unexpected refusal: {actual.stderr.decode()}")
    print(f"{compared} identical PCM/FRAMECRC outputs, {rows} identical frame records, "
          f"{len(failures)} matching refusals")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--public-frames", action="store_true",
                        help="check buffer identity and metadata in the linked FFmpeg build trees")
    args = parser.parse_args()
    check(args.stock, args.candidate)
    if args.public_frames:
        public_frames(args.stock, candidate=False)
        public_frames(args.candidate, candidate=True)
        print("Public AVFilter buffer identity and frame metadata passed on both builds; "
              "the checked filter also handles a size reduction queued during consumption")
