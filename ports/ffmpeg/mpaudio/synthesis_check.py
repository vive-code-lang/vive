"""Compare ordinary fixed synthesis with pinned FFmpeg DSP and its registered MP3 decoder."""
import argparse
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from ports.ffmpeg.mpaudio.check import corpus, link_flags
from ports.ffmpeg.mpaudio.client_check import DRIVER, SAN, cli, decode, extra_samples, oracle
from ports.ffmpeg.upstream.build import CACHE, PIN


def run(*args, **opts):
    return subprocess.run(args, check=True, **opts)


def generated(native, out):
    files = []
    for name in ("mp3_dct32_fixed", "mp3_synth_fixed"):
        c = out/(name + ".c")
        with c.open("w") as f:
            run(native, "export", HERE/"synthesis.vive", name, "vive_" + name, stdout=f)
        files.append(c)
    return files


def flags(a, build, san):
    return [a.cc, "-std=c11", "-O2", *(SAN if san else ()), "-I", ROOT/"core/runtime", "-I", HERE,
            "-I", build, "-I", (build/"src").resolve()]


def direct(a, procs, san):
    build = a.registered/"stock"
    exe = a.out/("direct-san" if san else "direct")
    run(*flags(a, build, san), HERE/"synthesis_probe.c", *procs, build/"libavcodec/libavcodec.a",
        build/"libavutil/libavutil.a", *link_flags(build), "-o", exe)
    return json.loads(run(exe, capture_output=True).stdout)


def fixed_decoder(a, san):
    build = a.registered/"vive"
    target = "libavcodec/mpegaudiodec_fixed.o"
    source = "src/libavcodec/mpegaudiodec_fixed.c"
    dry = run("make", "-sn", "-W", source, "V=1", target, cwd=build, capture_output=True, text=True)
    argv = shlex.split(next(line for line in dry.stdout.splitlines() if line.rstrip().endswith(source)))
    obj = a.out/("decoder-san.o" if san else "decoder.o")
    for option, path in (("-MF", obj.with_suffix(".d")), ("-MT", obj), ("-o", obj)):
        argv[argv.index(option)+1] = str(path)
    run(*argv, "-Dff_mpa_synth_filter_fixed=checked_synth_fixed", *(SAN if san else ()), cwd=build)
    return obj


def registered(a, synth, samples, san):
    build = a.registered/"vive"
    exe = a.out/("registered-san" if san else "registered")
    driver = a.out/"client-driver.c"
    driver.write_text(DRIVER)
    libs = [build/f"lib{lib}/lib{lib}.a" for lib in ("avformat", "avcodec", "swresample", "avutil")]
    run(*flags(a, build, san), "-DSYNTH_CODEC", "-DCHECK_SOURCE", driver, HERE/"client.c", HERE/"synthesis_probe.c",
        synth, fixed_decoder(a, san), *libs, "-L" + str(a.registered/"link"), *link_flags(build), "-o", exe)
    cases = []
    for path in samples:
        record = {"input": path.name}
        for pipe in (False, True):
            clock, packets, frames = oracle(a.registered, path, pipe)
            stock = cli(a.registered/"stock/ffmpeg", path, pipe, ["-c:a", "pcm_s16le", "-f", "s16le", "pipe:1"], ["-c:a", "mp3"])
            stock.check_returncode()
            status, trace, pcm = decode(exe, path, pipe, "mp3", "s16le")
            assert status == 0 and pcm == stock.stdout and trace["P"] == packets and trace["F"] == frames, (path, pipe)
            rate, channels = frames[0][2], frames[0][1]
            ticks = sum(p[4] for p in packets)
            slot_count = ticks * clock[0] * rate * channels // (clock[1] * 32)
            assert trace["CALLS"] == [[slot_count]] and slot_count > 0, (path.name, trace["CALLS"], slot_count)
            record["pipe" if pipe else "file"] = {"synthesis_calls":slot_count, "packets":len(packets),
                "frames":len(frames), "samples_per_channel":sum(f[0] for f in frames), "pcm_bytes":len(pcm)}
        cases.append(record)
    return cases


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--registered", type=Path, default=CACHE/"mpaudio-registered/layer3")
    p.add_argument("--samples", type=Path, default=CACHE/"mpaudio-registered/samples")
    p.add_argument("--native-c", type=Path, default=ROOT/"core/.lake/build/bin/nativeC")
    p.add_argument("--lame", help="LAME 3.100 library to add every missing MPEG rate/channel pair")
    p.add_argument("--out", type=Path, default=CACHE/"mpaudio-synthesis")
    p.add_argument("--report", type=Path)
    p.add_argument("--sanitize", action="store_true")
    p.add_argument("--cc", default=os.environ.get("CC", "cc"))
    a = p.parse_args()
    a.registered, a.out = a.registered.resolve(), a.out.resolve()
    a.out.mkdir(parents=True, exist_ok=True)
    procs = generated(a.native_c.resolve(), a.out)
    samples = corpus(a.samples.resolve())
    if a.lame:
        samples += extra_samples(a.out, a.lame)
    d = direct(a, procs, False)
    rows = registered(a, procs[1], samples, False)
    if a.sanitize:
        assert direct(a, procs, True) == d
        assert registered(a, procs[1], samples, True) == rows
    report = {"ffmpeg_revision":PIN, "release":d, "asan_ubsan":a.sanitize,
              "instrumented":"checked exports, probes, public client and recompiled registered fixed decoder; FFmpeg dependencies use release objects",
              "registered_harness":"fixed MP3 decoder calls the ordinary synthesis export in place of ff_mpa_synth_filter_fixed; production builds unchanged",
              "rate_channel_matrix_generated":bool(a.lame), "registered_inputs":rows}
    (a.report or a.out/"synthesis.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps(d), "registered file and pipe comparisons:", 2*len(rows))


if __name__ == "__main__":
    main()
