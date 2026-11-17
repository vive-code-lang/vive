"""Compare NIST SPHERE packets, PCM, dictionaries, seeks and native AVIO against FFmpeg 8.1.1."""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parent
CORE = PORT.parents[1] / "core"
sys.path.insert(0, str(PORT))
from nistsphere.fixtures import inputs
from upstream.packages.nistsphere import package
from upstream.registered_client import compile_recipe, link_client, overlay, registered_object


def programs(stock, work, native):
    rel = Path(package.caller + ".c")
    cc = compile_recipe(stock, rel)[0]
    src = overlay(stock, work, package)
    link = work / "link"
    archive = package.library(link, native, cc, CORE / "runtime")
    flags = ["-I" + str(link), "-DCONFIG_LIBVIVE_NISTSPHERE=1"]
    obj = registered_object(stock, rel, src, work / "nistsphere.o", *flags)
    cli = []
    for name in ("ffmpeg", "ffprobe"):
        lines = subprocess.check_output(["make", "-snW", "libavformat/libavformat.a", "V=1", name + "_g"],
                                        cwd=stock, text=True)
        cmd = shlex.split(next(row for row in lines.splitlines() if f" -o {name}_g " in row))
        i = cmd.index(name + "_g")
        target = work / name
        cmd[i:i + 1] = [target, obj]
        subprocess.run([*cmd, archive], cwd=stock, check=True)
        cli.append((stock / name, target))

    probes = []
    hooks = ["-Dff_alloc_extradata=nist_test_ff_alloc_extradata", "-Dav_dict_set=nist_test_av_dict_set"]
    for role, source, additional, libs in (("stock", stock / "src" / rel, [], []), ("surface", src, flags, [archive])):
        target = registered_object(stock, rel, source, work / (role + ".o"), *hooks, *additional)
        probes.append(link_client(stock, HERE / "api.c", work / ("api-" + role), [target], libs))
    return *cli, probes


FIELDS = ("format=format_name:format_tags:stream=index,codec_name,codec_type,sample_rate,channels,"
          "bits_per_sample,bits_per_raw_sample,time_base,duration_ts,extradata_size:"
          "packet=stream_index,pts,dts,duration,size,pos,flags")


def check(stock, work, native, samples, vendor):
    ffmpeg, ffprobe, probes = programs(stock, work, native)
    media = inputs(work / "fixtures", samples)
    counts = Counter()

    def pair(group, programs, opts, wire=None, env=None):
        old, new = (subprocess.run([exe, *opts], input=wire, capture_output=True, env=env) for exe in programs)
        assert old.returncode >= 0 and (old.returncode, old.stdout) == (new.returncode, new.stdout), (
            group, opts, old.returncode, new.returncode, old.stdout[:620], new.stdout[:620],
            old.stderr[:450], new.stderr[:450])
        counts[group] += 1
        return old

    if vendor:
        for file in sorted((vendor / "test").glob("123_*.sph")):
            # The four original embedded PCM recordings and the A-law recording
            # are supported by FFmpeg. Its two embedded µ-law Shorten streams
            # have an unknown coding tag and no registered codec.
            pcm = subprocess.check_output([vendor / "sph2pipe", "-p", "-f", "raw", file])
            codec = None if "ulaw" in file.name else "pcm_alaw" if "alaw" in file.name else "shorten"
            media[file.name] = file, codec, None if "ulaw" in file.name else pcm
    for name, (path, codec, expected) in media.items():
        for pipe in (False, True):
            source, wire = ("pipe:0", path.read_bytes()) if pipe else (path, None)
            probe = pair("probe", ffprobe, ["-v", "error", "-show_entries", FIELDS, "-of", "json", source], wire)
            summary = json.loads(probe.stdout or b"{}")
            if codec:
                assert probe.returncode == 0 and summary["streams"][0].get("codec_name") == codec, (name, summary, probe.stderr)
            if "ulaw_shn" in name:
                assert probe.returncode == 0 and "codec_name" not in summary["streams"][0]
            for decoder, fmt in (("copy","data"), ("pcm_s16le","s16le")):
                out = pair("packet_copy" if decoder == "copy" else "decoded_pcm", ffmpeg,
                           ["-v","error","-i",source,"-map","0:a:0","-c:a",decoder,"-f",fmt,"pipe:1"], wire)
                if expected is not None and decoder != "copy":
                    assert out.returncode == 0 and out.stdout == expected, (name, pipe, len(out.stdout), len(expected))
                if vendor and "ulaw_shn" in name and decoder != "copy":
                    assert out.returncode != 0 and not out.stdout
            if name in ("original-mulaw","pcm-16-0","pcm-24-1","ulaw","alaw","format-mulaw",
                        "metadata","padded-4096","wrapped-original-shorten"):
                for at in ("0","0.001","0.023","1.75"):
                    pair("seek", ffmpeg, ["-v","error","-ss",at,"-i",source,"-t","0.009","-map","0:a:0",
                                         "-c:a","pcm_s16le","-f","s16le","pipe:1"], wire)

    for name, (file, *_) in media.items():
        if name in ("original-mulaw","wrong-magic"):
            for size in (0,1,6,7,8,9,16,512,2048):
                row = pair("short_probe", probes, ["probe", file, str(size)])
                assert row.returncode == 0
                assert int(row.stdout.split()[1]) == (100 if name == "original-mulaw" and size >= 8 else 0)
        if name in ("original-mulaw","pcm-16-0","pcm-24-1","metadata","repeated","nul-lines","padded-4096",
                    "end-exact","padding-truncated","eof-before-end","wrong-magic","wrapped-original-shorten"):
            for quantum in (1,7,257,4096):
                for seekable in (0,1):
                    for stamp in (-1,17,1031):
                        args = ["io",file,str(quantum),str(seekable),str(int(name == "wrong-magic")),str(stamp)]
                        assert pair("custom_avio", probes, args).returncode == 0, args

    path = media["metadata"][0]
    dropped = pair("metadata_allocation_failure", probes, ["io",path,"31","1","1","-1"],
                   env={**os.environ,"NIST_FAIL_TAG":"1"})
    assert dropped.returncode == 0 and b"Sphere metadata append failed" in dropped.stderr
    assert b"open 0" in dropped.stdout and b"firstsecond" in dropped.stdout and b"tag after=" not in dropped.stdout

    # The original dereferences NULL when allocation fails here. A checked
    # decoder receives a clean ENOMEM before any private data can be accessed.
    wrapped = media["wrapped-original-shorten"][0]
    failure = subprocess.run([probes[1],"io",wrapped,"257","1","1","-1"],
                             env={**os.environ,"NIST_FAIL_EXTRA":"1"},capture_output=True,check=True)
    assert b"open -12" in failure.stdout and b"Sphere Shorten extradata allocation failed" in failure.stderr
    counts["shorten_allocation_failure"] = 1
    return dict(counts)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("samples", type=Path, help="FATE sample directory")
    parser.add_argument("--vendor", type=Path, help="LDC sph2pipe checkout with its compiled reference executable")
    parser.add_argument("--native", type=Path, default=CORE / ".lake/build/bin/nativeC")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        totals = check(args.stock.resolve(), Path(tmp), args.native.resolve(), args.samples.resolve(), args.vendor)
        print(json.dumps(totals))
        if args.report:
            args.report.write_text(json.dumps(totals, indent=2) + "\n")
