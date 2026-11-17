"""Qualify the OSQ decoder and demuxer through FFmpeg and an independent wire corpus."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from osq.fixtures import predictor_corpus
from upstream.avclient import client_link


def execute(build, tool, args, **kwargs):
    return subprocess.run([build/tool, "-v", "error", *args], capture_output=True, **kwargs)


def same(results, label):
    def observed(run):
        return run.returncode, run.stdout, re.sub(rb" @ 0x[0-9a-f]+", b"", run.stderr)
    if observed(results[0]) != observed(results[1]):
        raise ValueError(label, [(r.returncode, len(r.stdout), r.stderr[:240]) for r in results])
    return results[0]


def statistics(stock, core, native, cc, temp):
    source = HERE/"prediction.vive"
    subprocess.run([native, "export-many", source, temp, "osq_update_parameter", "vive_osq_update_parameter"],
                   check=True)
    command = client_link(stock)
    command[0] = cc
    command[command.index("ffprobe_g")] = temp/"statistics"
    command[1:1] = ["-std=c17", "-O2", "-DHAVE_AV_CONFIG_H", "-DBUILDING_avcodec",
                     "-I", str(stock), "-I", str((stock/"src").resolve()), "-I", str(core/"runtime"),
                     HERE/"statistics.c", temp/"vive_osq_update_parameter.c"]
    subprocess.run(command, cwd=stock, check=True)
    return subprocess.check_output([temp/"statistics"], text=True).strip()


def check(pair, samples, core, native, cc):
    builds = (pair/"stock", pair/"vive")
    report = {"fate": {}, "corpus": []}
    for mode, build in zip(("stock", "vive"), builds):
        subprocess.run(["make", "SAMPLES=" + str(samples), "fate-lossless-osq"], cwd=build, check=True)
        receipt = (build/"tests/data/fate/lossless-osq.rep").read_text().split(":", 2)[1]
        if receipt != "0":
            raise RuntimeError((build, receipt))
        report["fate"][mode] = int(receipt)
    official = samples/"lossless-audio/luckynight-partial.osq"
    pcm = same([execute(build, "ffmpeg", ["-i", official, "-f", "s16le", "pipe:1"]) for build in builds],
               official.name)
    if pcm.returncode or not pcm.stdout:
        raise RuntimeError(official, pcm.stderr)
    report["official_pcm_bytes"] = len(pcm.stdout)
    with tempfile.TemporaryDirectory() as td:
        temp = Path(td)
        report["statistics"] = statistics(builds[0], core, native, cc, temp)
        for depth, format in ((8, "u8"), (16, "s16le"), (20, "s32le"), (24, "s32le")):
            for channels in (1, 2):
                wire, expected = predictor_corpus(depth, channels)
                source = temp/"program.osq"
                source.write_bytes(wire)
                args = ["-show_entries", "stream=codec_name,sample_rate,sample_fmt,channels,duration,extradata_size:"
                        "packet=pos,size,pts,dts,flags", "-of", "compact", source]
                probe = same([execute(build, "ffprobe", args) for build in builds], (depth, channels, "probe"))
                if probe.returncode or b"codec_name=osq" not in probe.stdout:
                    raise RuntimeError((depth, channels, probe.stderr))
                for chunk in (7, 257, 4096):
                    args = ["-raw_packet_size", str(chunk), "-i", source, "-c:a", "pcm_" + format,
                            "-f", format, "pipe:1"]
                    output = same([execute(build, "ffmpeg", args) for build in builds], (depth, channels, chunk))
                    if output.returncode or output.stdout != expected:
                        raise ValueError((depth, channels, chunk, len(expected), output.stderr))
                report["corpus"].append({"depth": depth, "channels": channels, "frames": 180,
                                         "pcm_bytes": len(expected), "wire_bytes": len(wire)})
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--samples", type=Path, required=True)
    parser.add_argument("--core", type=Path, default=HERE.parents[2]/"core")
    parser.add_argument("--native", type=Path)
    parser.add_argument("--cc", default="clang")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    core = args.core.resolve()
    report = check(args.out.resolve(), args.samples.resolve(), core, args.native or core/".lake/build/bin/nativeC", args.cc)
    text = json.dumps(report, indent=2) + "\n"
    if args.report:
        args.report.write_text(text)
    print(text, end="")
