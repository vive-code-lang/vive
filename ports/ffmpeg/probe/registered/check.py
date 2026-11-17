"""Compare reports from the configured FFprobe and the pinned stock executable."""
import argparse
import json
from pathlib import Path
import subprocess


def fixtures(ffmpeg, work):
    def make(name, *args):
        path = work / name
        subprocess.run([ffmpeg, "-v", "error", "-y", *args, path], check=True)
        return path

    caption = work / "caption.srt"
    caption.write_text("1\n00:00:00,080 --> 00:00:00,620\na quoted \"caption\" & 雪\n")
    video = ["-f", "lavfi", "-i", "testsrc2=size=40x32:rate=10:duration=1.2"]
    audio = ["-f", "lavfi", "-i", "sine=frequency=540:sample_rate=32000:duration=1.2"]
    mp4 = make("reordered.mp4", *video, *audio, "-c:v", "mpeg4", "-bf", "2", "-c:a", "aac",
               "-movflags", "+faststart", "-metadata", "title=fields & \"雪\"")
    matroska = make("captioned.mkv", "-i", mp4, "-i", caption, "-map", "0", "-map", "1",
                    "-c", "copy", "-metadata:s:s", "language=fra")
    transport = make("programs.ts", "-i", mp4, "-map", "0", "-c:v", "mpeg2video", "-c:a", "mp2",
                     "-program", "program_num=73:st=0:st=1", "-f", "mpegts")
    flac = make("audio.flac", *audio, "-c:a", "flac")
    ogg = make("audio.ogg", "-i", flac, "-strict", "-2", "-c:a", "flac", "-f", "ogg")
    image = make("image.png", *video, "-frames:v", "1", "-threads:v", "1")
    return (mp4, matroska, transport, flac, ogg, image, caption)


def compare(app, stock, args, path=None, pipe=False, expected=None):
    source = [] if path is None else ["pipe:0" if pipe else str(path)]
    data = path.read_bytes() if pipe else None
    command = ["-v", "error", *args, *source]
    got, ref = (subprocess.run([exe, *command], input=data, capture_output=True) for exe in (app, stock))
    if expected is not None and ref.returncode != expected:
        raise AssertionError((command, "stock", ref.returncode, ref.stderr[:450]))
    if (got.returncode, got.stdout) != (ref.returncode, ref.stdout):
        pos = next((i for i, (a,b) in enumerate(zip(got.stdout, ref.stdout)) if a != b),
                   min(len(got.stdout),len(ref.stdout)))
        raise AssertionError((command, got.returncode, ref.returncode, pos,
                              got.stdout[max(0,pos-50):pos+200], ref.stdout[max(0,pos-50):pos+200], got.stderr[:250]))
    return got.stdout


def check(app, build, work):
    work.mkdir(parents=True, exist_ok=True)
    stock = build / "ffprobe"
    files = fixtures(build / "ffmpeg", work)
    results = {}
    selectors = [
        ["-show_entries", "packet=stream_index,pts,dts,flags:frame=media_type,stream_index,pts,pict_type,nb_samples"],
        ["-show_frames", "-show_packets", "-show_format", "-show_streams", "-show_chapters", "-show_programs", "-show_stream_groups"],
        ["-count_packets", "-count_frames", "-show_entries", "stream=index,codec_name,nb_read_packets,nb_read_frames:stream_tags"],
        ["-read_intervals", "%+#3", "-show_frames", "-show_packets", "-show_data_hash", "sha256"],
    ]
    for path in files:
        count = 0
        for pipe in [False, True]:
            for opts in selectors:
                for writer in ("json", "compact", "xml"):
                    compare(app, stock, ["-of",writer,*opts], path, pipe, 0)
                    count += 1
        results[path.name] = count
    more = [
        ["-select_streams","s:m:language:fra","-show_frames","-show_packets"],
        ["-select_streams","v:0","-read_intervals","0%+0.3,0.6%+#2","-show_frames","-show_packets"],
        ["-select_streams","a:0","-count_frames","-show_entries","stream=nb_read_frames"],
        ["-show_entries","stream=index", "-show_entries","frame=pts:stream=codec_type"],
        ["-show_entries","packet_side_data:frame_side_data:stream_tags:format_tags"],
        ["-show_entries","'stream' = 'index',codec_name: packet=pts, 'flags' ", "-read_intervals","%+#3"],
        ["-show_entries","stream_tags='language','an\\,unknownkey': format_tags=title"],
        ["-show_entries","format_tags=title:packet=flags,data","-show_data","-data_dump_format","base64","-read_intervals","%+#2"],
        ["-show_entries","program:program_stream=index,codec_name:stream_group"],
    ]
    writer_checks = 0
    for opts in more:
        for writer in ("default","compact","csv","json=compact=1","xml=q=1","flat","ini"):
            compare(app,stock,["-of",writer,*opts],files[1],expected=0)
            writer_checks += 1
    erroneous = work / "invalid.bin"
    erroneous.write_bytes(b"not a media file\x00\xff")
    bad_checks = 0
    for writer in ("default","json","xml","flat","ini"):
        for pipe in (False,True):
            compare(app,stock,["-of",writer,"-show_error"],erroneous,pipe,1)
            bad_checks += 1
    for args in [["-show_entries","unknown_section=field"],["-select_streams","a:not-a-number","-show_packets"],
                 ["-of","not-a-writer","-show_format"],["-read_intervals","bad%","-show_frames"]]:
        compare(app,stock,args,files[0],expected=1)
        bad_checks += 1
    inventory = {}
    for option in ("-demuxers","-decoders","-protocols","-sections","-show_versions","-show_pixel_formats"):
        output = compare(app,stock,[option],expected=0)
        inventory[option] = len(output.splitlines())
    return {"stock":subprocess.check_output([stock,"-version"],text=True).splitlines()[0],
            "fixtures":results,"file_pipe_comparisons":sum(results.values()),"writer_comparisons":writer_checks,
            "error_comparisons":bad_checks,"inventory_lines":inventory}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--app", type=Path, required=True)
    p.add_argument("--stock-build", type=Path, required=True)
    p.add_argument("--work", type=Path, required=True)
    p.add_argument("--report", type=Path)
    args = p.parse_args()
    result = json.dumps(check(args.app.resolve(),args.stock_build.resolve(),args.work.resolve()),indent=2) + "\n"
    if args.report: args.report.write_text(result)
    print(result,end="")
