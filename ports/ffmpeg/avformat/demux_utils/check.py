"""Compare FFmpeg's demux helper API, then read real chapters, cover art and AVC-Intra."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "upstream"))
from avclient import client_link


def client(build, path, objects):
    cmd = client_link(build)
    i = cmd.index("ffprobe_g")
    src = (build / "src").resolve()
    cmd[i:i + 1] = [path, "-std=c17", "-I", build, "-I", src, "-I", src / "compat/stdbit",
                    HERE / "probe.c", *objects]
    subprocess.run(cmd, cwd=build, check=True)
    with path.with_suffix(".trace").open("wb") as trace, path.with_suffix(".log").open("wb") as log:
        subprocess.run([path], check=True, stdout=trace, stderr=log)
    return path.with_suffix(".trace").read_bytes(), path.with_suffix(".log").read_bytes()


def compare(tools, program, args, label):
    outputs = []
    for directory in tools:
        child = subprocess.run([directory / program, "-v", "error", *args], capture_output=True)
        if child.returncode:
            raise RuntimeError(f"{directory / program} exited {child.returncode} for {label}: "
                               f"{child.stderr.decode(errors='replace')}")
        outputs.append(child.stdout)
    if outputs[0] != outputs[1]:
        raise ValueError(f"{label}: {program} outputs differ ({len(outputs[0])}, {len(outputs[1])} bytes)")
    return outputs[0]


def generate_avci(ffmpeg, out):
    """Encode a two-frame 10-bit fixture with libx264, then write a MOV without avcC."""
    out.mkdir(parents=True, exist_ok=True)
    mxf, mov = out / "avci100.mxf", out / "avci100.mov"
    base = [ffmpeg, "-nostdin", "-v", "error", "-y"]
    subprocess.run([*base, "-f", "lavfi", "-i", "testsrc2=size=1920x1080:rate=25",
                    "-frames:v", "2", "-an", "-vf", "format=yuv422p10le", "-c:v", "libx264",
                    "-x264-params", "avcintra-class=100", mxf], check=True)
    subprocess.run([*base, "-i", mxf, "-map", "0:v:0", "-c:v", "copy",
                    "-tag:v", "ai12", "-write_tmcd", "0", mov], check=True)
    return mov


def media(stock, candidate, samples, avci):
    tools = (stock, candidate)

    def describe(path):
        args = ["-show_streams", "-show_chapters", "-show_data", "-of", "json", path]
        return json.loads(compare(tools, "ffprobe", args, path.name))

    def packets(path, index, args):
        return compare(tools, "ffmpeg", ["-nostdin", "-i", path, "-map", f"0:{index}", *args, "pipe:1"], path.name)

    if samples:
        names = ("Californication_cover.wma", "Owner-iTunes_9.0.3.15.m4a", "cover_art.flac",
                 "luckynight_cover.ape", "luckynight_cover.wv", "ogg_vorbiscomment_cover.opus",
                 "wma_with_ID3_APIC_trimmed.wma", "wma_with_metadata_library_object_tag_trimmed.wma")
        pictures = total = 0
        for name in names:
            path = samples / "cover_art" / name
            covers = [s for s in describe(path)["streams"] if s["disposition"]["attached_pic"]]
            if not covers:
                raise ValueError(f"{path}: sample has no attached picture")
            for stream in covers:
                image = packets(path, stream["index"], ["-c", "copy", "-frames:v", "1", "-f", "data"])
                if not image:
                    raise ValueError(f"{path}: no picture data on stream {stream['index']}")
                total += len(image)
                pictures += 1
        path = samples / "vorbis/vorbis_chapter_extension_demo.ogg"
        desc = describe(path)
        if not desc["chapters"]:
            raise ValueError(f"{path}: sample has no chapter metadata")
        stream = next(s for s in desc["streams"] if s["codec_type"] == "audio")
        pcm = packets(path, stream["index"], ["-frames:a", "4", "-c:a", "pcm_s16le", "-f", "s16le"])
        if not pcm:
            raise ValueError(f"{path}: first chapter produced no audio")
        print(f"{len(names)} cover-art samples, {pictures} pictures ({total} bytes), "
              f"{len(desc['chapters'])} Ogg chapters and {len(pcm)} decoded PCM bytes matched")
    if avci:
        stream = next(s for s in describe(avci)["streams"] if s["codec_type"] == "video")
        if stream["codec_name"] != "h264" or "Intra" not in stream["profile"] or not stream.get("extradata_size"):
            raise ValueError(f"expected AVC-Intra with parameter sets in {avci}")
        raw = packets(avci, stream["index"], ["-frames:v", "2", "-pix_fmt", "yuv422p10le", "-f", "rawvideo"])
        if not raw:
            raise ValueError(f"no decoded frames in {avci}")
        print(f"{avci.name}: {stream['codec_tag_string']}, {stream['extradata_size']} parameter-set bytes "
              f"and {len(raw)} decoded video bytes matched")


def check(stock, candidate, out, objects=(), samples=None, avci=None):
    out.mkdir(parents=True, exist_ok=True)
    reference = client(stock, out / "stock-client", ())
    checked = client(stock if objects else candidate, out / "surface-client", objects)
    if reference != checked:
        for a, b in zip(reference[0].splitlines(), checked[0].splitlines()):
            if a != b:
                raise ValueError(f"demux utility differs\nstock {a.decode()}\nVive  {b.decode()}")
        raise ValueError(f"demux utility trace or log differs; inspect {out}")
    print(f"{len(reference[0].splitlines())} demux utility histories and native diagnostics matched")
    if samples or avci:
        if objects and stock.resolve() == candidate.resolve():
            raise ValueError("for public media supply the linked candidate ffmpeg and ffprobe in CANDIDATE")
        media(stock, candidate, samples, avci)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--object", action="append", default=[], type=Path)
    parser.add_argument("--samples", type=Path, help="official FATE sample root")
    fixtures = parser.add_mutually_exclusive_group()
    fixtures.add_argument("--avci", type=Path, help="AVC-Intra MOV or MXF whose demuxer supplies missing parameter sets")
    fixtures.add_argument("--generate-avci", type=Path, metavar="FFMPEG",
                          help="create a two-frame ai12 MOV with an independent FFmpeg that includes libx264")
    args = parser.parse_args()
    avci = generate_avci(args.generate_avci, args.out) if args.generate_avci else args.avci
    check(args.stock.resolve(), args.candidate.resolve(), args.out.resolve(),
          [o.resolve() for o in args.object], args.samples, avci)
