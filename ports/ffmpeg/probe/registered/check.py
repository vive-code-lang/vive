"""Compare reports from the configured FFprobe and the pinned stock executable."""
import argparse
import json
import struct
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


def malformed_title(work):
    def chunk(tag, body):
        return tag + struct.pack("<I",len(body)) + body + (b"\0" if len(body) % 2 else b"")
    pcm = struct.pack("<HHIIHH",1,1,8000,16000,2,16)
    infos = b"INFO" + chunk(b"INAM", b'quote="<&>" \xff\xed\xa0\x80\xef\xbf\xbf\x0b end\0')
    payload = b"WAVE" + chunk(b"fmt ",pcm) + chunk(b"LIST",infos) + chunk(b"data",bytes(72))
    path = work / "invalid-title.wav"
    path.write_bytes(chunk(b"RIFF",payload))
    return path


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
    malformed = malformed_title(work)
    validity = 0
    for writer in ("default", "json", "compact", "csv", "flat", "ini", "xml"):
        for policy in ("replace", "ignore", "fail"):
            for pipe in (False, True):
                compare(app,stock,["-of",writer+"=sv="+policy,"-show_entries","format_tags=title"],malformed,pipe)
                validity += 1
    commands = [
        (["-show_format", "-print_filename", "input label"], files[0], 0),
        (["-show_frames","-select_streams","v","-codec:v","mpeg4","-read_intervals","%+#2"],files[0],0),
        (["-show_frames","-codec:v","not-a-real-decoder"],files[0],1),
        (["-f","matroska","-show_format"],files[1],0),
        (["-f","missing-format","-show_format"],files[0],1),
        (["-show_optional_fields","AUT o","-show_format"],files[0],1),
        (["-show_optional_fields","never","-show_optional_fields","ignored","-show_format"],files[0],0),
        (["-show_error"],None,1),
        (["-bitexact","-show_versions"],None,1),
        (["-show_entries","pixel_format=name"],None,0),
    ]
    for args,path,status in commands:
        compare(app,stock,["-of","json",*args],path,expected=status)
    inventory = {}
    for option in ("-demuxers","-decoders","-protocols","-sections","-show_pixel_formats"):
        output = compare(app,stock,[option],expected=0)
        inventory[option] = len(output.splitlines())
    versions = []
    for binary in (app, stock):
        report = json.loads(subprocess.check_output([binary,"-v","error","-of","json","-show_versions"]))
        config = report["program_version"].pop("configuration")
        version = subprocess.check_output([binary,"-version"],text=True)
        if "configuration: "+config not in version: raise AssertionError((binary,config))
        versions.append(report)
    if versions[0] != versions[1]: raise AssertionError(versions)
    return {"stock":subprocess.check_output([stock,"-version"],text=True).splitlines()[0],
            "fixtures":results,"file_pipe_comparisons":sum(results.values()),"writer_comparisons":writer_checks,
            "error_comparisons":bad_checks,"utf8_comparisons":validity,"cli_comparisons":len(commands),
            "library_versions":len(versions[0]["library_versions"]),"inventory_lines":inventory}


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
