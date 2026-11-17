"""Exercise FFmpeg's output metadata, chapters, programs, dispositions and IAMF groups."""
import argparse
import json
from pathlib import Path
import re
import struct
import subprocess
import tempfile
import wave


def compare(stock, candidate, probe, work):
    wav = work / "audio.wav"
    with wave.open(str(wav), "wb") as writer:
        writer.setparams((2, 2, 48000, 0, "NONE", "not compressed"))
        writer.writeframes(b"".join(struct.pack("<hh", (i * 31) % 32767, -((i * 13) % 32767)) for i in range(12000)))
    (work / "meta.txt").write_text(";FFMETADATA1\ntitle=source\nartist=player\n"
                                   "[CHAPTER]\nTIMEBASE=1/1000\nSTART=0\nEND=100\ntitle=opening\n"
                                   "[CHAPTER]\nTIMEBASE=1/1000\nSTART=100\nEND=250\ntitle=ending\n")
    source = ["-i", "audio.wav"]
    copy = ["-map", "0:a", "-c", "copy"]
    audio = "type=iamf_audio_element:id=7:st=0,layer=ch_layout=stereo"
    mix = ("type=iamf_mix_presentation:id=9:stg=0:annotations=en-us=Presentation,"
           "submix=parameter_id=100:parameter_rate=48000|element=stg=0:parameter_id=101:parameter_rate=48000:annotations=en-us=Stereo"
           "|layout=sound_system=stereo")
    iamf = [*source, "-map", "0:a", "-c:a", "flac", "-streamid", "0:0", "-stream_group", audio]
    baseline = ["-i", "with-meta.mka", "-map", "0:a", "-c:a", "copy"]
    cases = [
        ("chapter-import", [*source, "-i", "meta.txt", *copy, "-map_metadata", "1", "-map_chapters", "1",
                            "-metadata:s:a:0", "title=stream", "with-meta.mka"], "with-meta.mka", None),
        ("chapter-clip", ["-ss", "0.08", *baseline, "-t", "0.12", "-metadata:c:1", "title=clipped", "out.mka"], "out.mka", None),
        ("map-from-stream", [*baseline, "-map_metadata", "0:s:a", "-metadata", "title=override", "out.mka"], "out.mka", None),
        ("disable-metadata", [*baseline, "-map_metadata", "-1", "-map_chapters", "-1", "out.mka"], "out.mka", None),
        ("default-disposition", [*source, "-map", "0:a", "-map", "0:a", "-c", "flac", "out.mka"], "out.mka", None),
        ("manual-disposition", [*source, "-map", "0:a", "-map", "0:a", "-c", "flac", "-disposition:a:0", "0",
                                "-disposition:a:1", "default+original", "out.mka"], "out.mka", None),
        ("program", [*source, "-map", "0:a", "-c:a", "mp2", "-program", "program_num=77:title=Music:st=0",
                     "-metadata:p:0", "service_provider=example", "out.ts"], "out.ts", None),
        ("manual-iamf", [*iamf, "-stream_group", mix, "source.iamf"], "source.iamf", None),
        ("map-iamf", ["-i", "source.iamf", "-map", "0", "-c", "copy", "-stream_group", "map=0=0:st=0",
                      "-stream_group", "map=0=1:stg=0", "-streamid", "0:0", "mapped.iamf"], "mapped.iamf", None),
        ("submix-missing-group", [*iamf, "-stream_group", mix.replace("element=stg=0", "element=stg=99"), "out.iamf"], None, "Invalid or missing stream group index"),
        ("layer-unknown-key", [*source, *copy, "-stream_group", audio + ":nonsense=1", "out.iamf"], None, "Unknown layer key"),
        ("input-map-bad-group", ["-i", "source.iamf", "-map", "0", "-c", "copy", "-stream_group", "map=0=98", "out.iamf"], None, "Invalid input stream group index"),
        ("missing-layer", [*source, *copy, "-stream_group", "type=iamf_audio_element:st=0", "out.iamf"], None, "No layer in audio element specification"),
        ("group-reuse-extra-options", [*source, *copy, "-stream_group", "map=0=0,layer=ch_layout=stereo", "out.iamf"], None, "Unexpected extra parameters"),
        ("program-unknown-key", [*source, *copy, "-program", "title=p:nonsense=q", "out.ts"], None, "Unknown program key"),
        ("invalid-chapter", [*baseline, "-metadata:c:8", "title=invalid", "out.mka"], None, "Invalid chapter index 8"),
        ("invalid-map-file", [*baseline, "-map_metadata", "8:g", "out.mka"], None, "Invalid input file index 8"),
        ("unmatched-input-stream", [*baseline, "-map_metadata", "0:s:v", "out.mka"], None, "does not match  any streams"),
    ]
    rows = []
    for name, args, filename, diagnostic in cases:
        outputs = []
        for label, exe in [("stock", stock), ("checked", candidate)]:
            folder = work / label
            folder.mkdir(exist_ok=True)
            for resource in ("audio.wav", "meta.txt"):
                if not (folder / resource).exists():
                    (folder / resource).symlink_to(work / resource)
            r = subprocess.run([exe, "-hide_banner", "-nostdin", "-y", "-loglevel", "error", "-bitexact", *args[:-1], "-bitexact", args[-1]],
                               cwd=folder, capture_output=True)
            errors = re.sub(rb"0x[0-9a-fA-F]+", b"ADDR", r.stderr)
            if bool(r.returncode) != bool(diagnostic) or diagnostic and diagnostic.encode() not in errors:
                raise ValueError((name, label, r.returncode, errors.decode(errors="replace")))
            payload, observation = None, None
            if filename:
                payload = (folder / filename).read_bytes()
                rprobe = subprocess.run([probe, "-v", "error", "-of", "json", "-show_streams", "-show_chapters",
                                         "-show_programs", "-show_stream_groups", "-show_format", filename],
                                        cwd=folder, capture_output=True, check=True)
                observation = json.loads(rprobe.stdout)
                if name == "chapter-import":
                    assert len(observation["chapters"]) == 2 and observation["format"]["tags"]["title"] == "source"
                elif name == "program":
                    assert observation["programs"][0]["program_num"] == 77
                elif name == "manual-disposition":
                    assert [s["disposition"]["default"] for s in observation["streams"]] == [0,1]
                elif name in ("manual-iamf", "map-iamf"):
                    assert len(observation["stream_groups"]) == 2
            outputs.append((r.returncode, errors, payload, observation))
        if outputs[0] != outputs[1]:
            raise ValueError((name, "output bytes, tags, program/group/chapter structure, or diagnostics differ",
                              [(o[0], len(o[2] or b"")) for o in outputs]))
        rows.append({"case": name, "status": outputs[0][0], "bytes": len(outputs[0][2] or b"")})
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--probe", type=Path)
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    stock = args.stock.resolve()
    probe = (args.probe or stock.with_name("ffprobe")).resolve()
    with tempfile.TemporaryDirectory(prefix="vive-ffmpeg-output-metadata-") as directory:
        rows = compare(stock,args.candidate.resolve(),probe,Path(directory))
    result = json.dumps(rows, indent=2)
    print(result)
    if args.report:
        args.report.write_text(result + "\n")
