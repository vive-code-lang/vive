"""Compare RIFF WAV, RF64 and Wave64 through registered FFmpeg commands on files and pipes."""
import argparse
import json
from pathlib import Path
import struct
import subprocess
import tempfile

INPUTS = (
    ("chapters", "wav/200828-005.wav"), ("smv", "smv/clock.smv"),
    ("xma2", "xma2/xma2-multistream-tail.xma"), ("w64", "w64/w64-pcm16.w64"),
    ("wma", "wav/FLCL_Ending_My-short.wav"), ("pcm24", "audio-reference/divertimenti_2ch_96kHz_s24.wav"),
)
FIELDS = ("format=format_name,duration:format_tags:stream=index,codec_name,codec_tag_string,sample_rate,"
          "channels,time_base,start_pts,duration_ts,extradata:stream_tags:chapter:chapter_tags:"
          "packet=stream_index,pts,dts,duration,pos,size,flags:packet_side_data")


def run(program, args, data=None):
    # Let the demuxer drain a real input pipe while it writes unbounded decoded output.
    with tempfile.TemporaryFile() as output, tempfile.TemporaryFile() as errors:
        answer = subprocess.run([program, "-v", "error", *map(str, args)], input=data,
                                stdout=output, stderr=errors)
        if answer.returncode < 0:
            errors.seek(0)
            raise RuntimeError((str(program), args, answer.returncode, errors.read()[-400:]))
        output.seek(0)
        return answer.returncode, output.read()


def observe(tools, source, pipe):
    media = source.read_bytes() if pipe else None
    src = "pipe:0" if pipe else source
    def paired(tool, args):
        outcomes = [run(build / tool, args, media) for build in tools]
        if outcomes[0] != outcomes[1]:
            raise AssertionError((source.name, "pipe" if pipe else "file", args,
                                  [(rc, len(data)) for rc, data in outcomes]))
        return outcomes[0]
    rc, data = paired("ffprobe", ["-show_error", "-show_data", "-show_format", "-show_streams",
                                  "-show_chapters", "-show_packets", "-show_entries", FIELDS, "-of", "json", src])
    obj = json.loads(data or b"{}")
    packets = paired("ffmpeg", ["-i", src, "-map", "0", "-c", "copy", "-f", "framecrc", "pipe:1"])
    audio = paired("ffmpeg", ["-i", src, "-map", "0:a:0", "-c:a", "pcm_s16le", "-f", "s16le", "pipe:1"])
    row = dict(probe=rc, streams=[s.get("codec_name") for s in obj.get("streams", [])],
               chapters=len(obj.get("chapters", [])), packets=len(obj.get("packets", [])),
               packet_exit=packets[0], audio_exit=audio[0], pcm_bytes=len(audio[1]))
    if not pipe:
        assert rc == packets[0] == audio[0] == 0 and audio[1], (source, row)
    if any(st.get("codec_name") == "smvjpeg" for st in obj.get("streams", [])):
        video = paired("ffmpeg", ["-i", src, "-map", "0:v:0", "-c:v", "rawvideo", "-f", "rawvideo", "pipe:1"])
        row.update(video_exit=video[0], video_bytes=len(video[1]))
        if not pipe:
            assert video[0] == 0 and video[1]
    return row


def output_profiles(tools, out):
    values = [((i * 71 + c * 423) & 65535) - 32768 for i in range(2307) for c in (0, 1)]
    pcm = struct.pack("<" + "h" * len(values), *values)
    profiles = (
        ("classic", "wav", "pcm_s16le", ()),
        ("bext", "wav", "pcm_s24le", ("-write_bext", "1", "-metadata", "description=Independent fields",
                                           "-metadata", "originator=Vive", "-metadata", "time_reference=8589934593")),
        ("rf64", "wav", "pcm_f32le", ("-rf64", "always")),
        ("reserve", "wav", "pcm_s16le", ("-rf64", "auto")),
        ("peak8", "wav", "pcm_s16le", ("-write_peak", "on", "-peak_format", "1", "-peak_ppv", "1",
                                         "-peak_block_size", "17")),
        ("peak16", "wav", "pcm_s16le", ("-write_peak", "on", "-peak_format", "2", "-peak_ppv", "2")),
        ("peak-only", "wav", "pcm_s16le", ("-write_peak", "only", "-peak_block_size", "24")),
        ("w64", "w64", "pcm_s16le", ()),
    )
    result = []
    for name, fmt, codec, options in profiles:
        for pipe in (False, True):
            file = out / f"{name}-{'pipe' if pipe else 'file'}.{fmt}"
            dest = "pipe:1" if pipe else file
            wires = []
            for build in tools:
                args = ["-y", "-fflags", "+bitexact", "-f", "s16le", "-ar", "48000", "-ac", "2",
                        "-i", "pipe:0", "-map_metadata", "-1", "-metadata", "title=round trip",
                        "-flags:a", "+bitexact", "-fflags", "+bitexact", "-c:a", codec, *options, "-f", fmt, dest]
                rc, data = run(build / "ffmpeg", args, pcm)
                assert rc == 0, (name, pipe, build)
                wires.append(data if pipe else file.read_bytes())
            assert wires[0] == wires[1] and wires[0], (name, pipe)
            wire = wires[0]
            if name == "rf64":
                assert wire.startswith(b"RF64") and b"ds64" in wire
            if name == "bext":
                assert b"bext" in wire
            decoded_bytes = None
            if name != "peak-only":
                peers = [run(build / "ffmpeg", ["-f", fmt, "-i", "pipe:0", "-c:a", "pcm_s16le",
                                                 "-f", "s16le", "pipe:1"], wire) for build in tools]
                assert peers[0] == peers[1], (name, pipe, "peer decode")
                if not pipe:
                    # The Wave64 writer includes its eight-byte data alignment in the chunk extent.
                    expected = pcm + bytes(-len(pcm) % 8) if fmt == "w64" else pcm
                    assert peers[0] == (0, expected), (name, len(peers[0][1]), len(expected))
                decoded_bytes = len(peers[0][1])
            elif not pipe:
                assert b"levl" in wire and b"data" not in wire
            result.append(dict(profile=name, pipe=pipe, wire_bytes=len(wire), peer_pcm_bytes=decoded_bytes))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--samples", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    tools = (args.stock.resolve(), args.candidate.resolve())
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    for name in ("demuxer=wav", "muxer=wav", "demuxer=w64", "muxer=w64"):
        results = [subprocess.check_output([build / "ffmpeg", "-hide_banner", "-h", name],
                                           stderr=subprocess.STDOUT) for build in tools]
        assert results[0] == results[1] and b"Unknown format" not in results[0], name
    originals = {}
    for name, path in INPUTS:
        originals[name] = []
        for pipe in (False, True):
            originals[name].append(observe(tools, args.samples / path, pipe))
            print(name, "pipe" if pipe else "file", originals[name][-1], flush=True)
    written = output_profiles(tools, out)
    (out / "result.json").write_text(json.dumps(dict(originals=originals, outputs=written), indent=2) + "\n")
    print(f"{len(originals)} original recordings over files and pipes, {len(written)} peer writer "
          "routes and 4 public option lists matched")


if __name__ == "__main__":
    main()
