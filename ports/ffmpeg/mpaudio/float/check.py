"""Grade the registered Layer III float DSP against the pinned stock FFmpeg."""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
MPA = HERE.parent
sys.path.insert(0, str(MPA.parents[2]))
from ports.ffmpeg.mpaudio import check as registration
from ports.ffmpeg.mpaudio.float.antialias_check import oracle
from ports.ffmpeg.mpaudio.float.build import REGISTERED, install_window_order, objects
from ports.ffmpeg.mpaudio.float.spectrum import compare as compare_spectrum
from ports.ffmpeg.mpaudio.scalefactors_check import intensity_fixture
from ports.ffmpeg.mpaudio.spectral_registered_check import make_command

SYMBOLS = tuple("vive_" + name for name in REGISTERED)
OBSERVED = tuple("vive_" + name for pair in (
    ("mp3_requant_float", "mp3_requant_host"),
    ("mp3_stereo_registered", "mp3_stereo_host"),
    ("mp3_antialias_float", "mp3_antialias_host"),
    ("mp3_imdct_float", "mp3_imdct_host"),
    ("mp3_dct32_float", "mp3_dct32_host"),
    ("mp3_float_window", "mp3_float_window_host"),
) for name in pair)
STAGES = ("requant", "stereo", "antialias", "hybrid", "dct", "window")
SAN = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]


def ambient_counts(trace):
    line, = (line for line in trace.splitlines() if line.startswith("AMBIENT "))
    return dict(zip(STAGES, map(int, line.split()[1:]), strict=True))



def client(build, output, cc, observed=False, instrumented=()):
    src = (build / "src").resolve()
    flags = ["-DVIVE_PROBE=" + str(int(observed)), "-I", build, "-I", src]
    objects = list(instrumented)
    if observed:
        mode = "sanitize" if instrumented else "observed"
        redirect = ["-D" + symbol + "=__wrap_" + symbol for symbol in OBSERVED]
        objects.insert(0, registration.decoder_object(build, output.parent, "float", mode, redirect))
        flags.extend("-D__real_" + symbol + "=" + symbol for symbol in OBSERVED)
    else:
        flags.append("-DVIVE_FLOAT_CPU_ONLY")
    libs = [build / name / (name + ".a") for name in ("libavformat", "libavcodec", "libavutil")]
    link = build.parent / "link"
    if (link / "libvive_mpaudio.a").is_file():
        libs.extend(["-L" + str(link), link / "libvive_mpaudio.a"])
    sanitizer = SAN if instrumented else []
    subprocess.run([cc, "-std=c11", "-O2", *sanitizer, *flags, MPA / "registered_api.c",
                    HERE / "observe.c", *objects, *libs, *registration.link_flags(build), "-o", output], check=True)
    return output


def direct(stock, work, core, cc):
    src = (stock / "src").resolve()
    reference = work / "reference.c"
    reference.write_text(oracle(src / "libavcodec"))
    stock_obj = work / "reference.o"
    subprocess.run([cc, "-O3", "-fno-signed-zeros", "-fno-math-errno", "-DREF_NAME=ref_antialias",
                    "-c", reference, "-o", stock_obj], check=True)
    compiled = objects(work / "san", core, cc, sanitize=True)
    install_window_order(work, cc, src)
    fused = work / "fused.c"
    with fused.open("w") as stream:
        subprocess.run([core / ".lake/build/bin/nativeC", "export", HERE / "butterfly.vive",
                        "mp3_aa_pair_fused", "vive_test_fused_pair"], stdout=stream, check=True)
    probe = work / "direct"
    subprocess.run([cc, "-O2", "-ffp-contract=off", "-frounding-math", *SAN, "-I", stock, "-I", src,
                    "-I", work, "-I", core / "runtime", HERE / "registered_dsp_probe.c", fused,
                    stock_obj, *compiled, stock / "libavcodec/libavcodec.a", stock / "libavutil/libavutil.a",
                    *registration.link_flags(stock), "-o", probe], check=True)
    return subprocess.check_output([probe], text=True).strip(), compiled


def decode(exe, sample, codec, scalar=False):
    fmt = "f32le" if codec == "mp3float" else "s16le"
    flags = ["-cpuflags", "0"] if scalar else []
    return subprocess.check_output([exe, "-v", "error", *flags, "-threads", "1", "-c:a", codec,
                                    "-f", "mp3", "-i", sample, "-f", fmt, "pipe:1"], stderr=subprocess.PIPE)


def mutant(build, work, core, cc, filename, before, after):
    dest = work / filename.stem
    dest.mkdir(exist_ok=True)
    text = filename.read_text()
    assert text.count(before) == 1
    # Build the same package as the registered decoder. A mutation then reaches
    # every importing root, including the alternate arithmetic used on refusal.
    tree = dest / "fixture"
    package = tree / "ports/ffmpeg/mpaudio"
    shutil.copytree(MPA, package, dirs_exist_ok=True, ignore=shutil.ignore_patterns("__pycache__", "results"))
    if not (tree / "core").exists():
        (tree / "core").symlink_to(MPA.parents[2] / "core", target_is_directory=True)
    (package / filename.relative_to(MPA)).write_text(text.replace(before, after))
    spec = importlib.util.spec_from_file_location("mutated_float_build", package / "float/build.py")
    builder = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(builder)
    compiled = builder.objects(dest, core, cc)
    link = make_command(build, "ffmpeg_g", "-W", "libavcodec/libavcodec.a")
    exe = dest / "ffmpeg"
    link[link.index("ffmpeg_g")] = exe
    index = link.index("-lavcodec")
    subprocess.run([*link[:index], *compiled, *link[index:]], cwd=build, check=True)
    return exe


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "checked", "float-core", "samples", "work", "report"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--float-revision", required=True)
    parser.add_argument("--vectors", type=Path, help="minimp3/vectors at ea99364f, if stored separately")
    parser.add_argument("--cc", default=os.environ.get("CC", "cc"))
    args = parser.parse_args()
    stock, checked, core, samples, work = (p.resolve() for p in
            (args.stock, args.checked, args.float_core, args.samples, args.work))
    work.mkdir(parents=True, exist_ok=True)
    direct_report, san_dsp = direct(stock, work, core, args.cc)
    stock_api = client(stock, work / "stock-api", args.cc)
    checked_api = client(checked, work / "checked-api", args.cc)
    observed_api = client(checked, work / "observed-api", args.cc, observed=True)
    san_api = client(checked, work / "san-api", args.cc, observed=True, instrumented=san_dsp)
    inputs = sorted(samples.glob("*.mp3")) + sorted((samples / "mp3-conformance").glob("*.bit"))
    vectors = (args.vectors or samples / "minimp3").resolve()
    external = [vectors / name for name in ("l3-he_mode.bit", "l3-test45.bit", "l3-test46.bit")]
    inputs += [samples / "mpegaudio/extra_overread.mp3", *(path for path in external if path.is_file())]
    authored = work / "intensity-8khz.mp3"
    authored.write_bytes(intensity_fixture())
    inputs.append(authored)
    assert external[0].is_file() and 17 <= len(inputs) <= 19, inputs
    rows = []
    for path in inputs:
        label = ("authored/" + path.name if path == authored else "minimp3/" + path.name
                 if path in external else str(path.relative_to(samples)))
        for codec, formats in (("mp3", ("s16", "s16p")), ("mp3float", ("flt", "fltp"))):
            for fmt in formats:
                for cpu, env in (("default", {}), ("scalar", {"VIVE_FLOAT_PORTABLE": "1"})):
                    pairs = [registration.api(exe, codec, fmt, path, work, env)
                             for exe in (stock_api, checked_api, observed_api, san_api)]
                    status, trace, pcm, _ = pairs[0]
                    assert all((status, trace, pcm) == pair[:3] for pair in pairs), (label, codec, fmt, cpu)
                    stats, = [s for s in pairs[-1][-1].splitlines() if s.startswith("DSP ")]
                    counts = [int(v) for v in stats.split()[1:]]
                    rq, = [x for x in pairs[-1][-1].splitlines() if x.startswith("REQUANT ")]
                    rq_calls, positive, negative, rq_refused = map(int, rq.split()[1:])
                    assert rq_refused == 0 and bool(rq_calls) == (codec == "mp3float")
                    stereo, = (line for line in pairs[-1][-1].splitlines() if line.startswith("STEREO "))
                    stereo_calls, intensity, stereo_refused = map(int, stereo.split()[1:])
                    assert not stereo_refused and (codec == "mp3float" or stereo_calls == 0)
                    dct, = (line for line in pairs[-1][-1].splitlines() if line.startswith("DCT "))
                    dct_counts = [int(word) for word in dct.split()[1:]]
                    assert not dct_counts[-1] and bool(sum(dct_counts[:3])) == (codec == "mp3float")
                    hybrid, = (line for line in pairs[-1][-1].splitlines() if line.startswith("HYBRID "))
                    hybrid_counts = [int(word) for word in hybrid.split()[1:]]
                    assert not hybrid_counts[-1] and bool(sum(hybrid_counts[:2])) == (codec == "mp3float")
                    ambient = ambient_counts(pairs[-1][-1])
                    if codec == "mp3float":
                        assert sum(counts[0:3]) and sum(counts[3:6])
                        assert bool(counts[3]) == (cpu == "scalar") and bool(sum(counts[4:6])) == (cpu == "default")
                    else:
                        assert not sum(counts) and not any(ambient.values())
                    assert counts[-2:] == [0, 0]
                    rows.append(dict(input=label, codec=codec, format=fmt, cpu=cpu, status=status, pcm_bytes=len(pcm),
                                     packet_frame_owner_end=trace[-1], requant=rq_calls, escapes=[positive, negative],
                                     antialias=counts[:3], window=counts[3:6],
                                     stereo=stereo_calls, intensity_lines=intensity, dct=dct_counts[:3],
                                     hybrid=hybrid_counts[:2], ambient=ambient))
        for scalar in (False, True):
            for codec in ("mp3float", "mp3"):
                pcm = decode(stock / "ffmpeg", path, codec, scalar)
                assert decode(checked / "ffmpeg", path, codec, scalar) == pcm, (label, codec, scalar)

    assert all(sum(row["escapes"][sign] for row in rows) for sign in range(2))
    spectra = compare_spectrum(stock, checked, inputs, work / "spectrum", args.cc)
    example = samples / "mp3-conformance/compl.bit"
    allowed = registration.api(stock_api, "mp3float", "fltp", example, work)
    for exe in (observed_api, san_api):
        denied = registration.api(exe, "mp3float", "fltp", example, work, {"VIVE_FLOAT_REFUSE": "1"})
        assert allowed[:3] == denied[:3] and any(
               x.startswith("DSP ") and x.endswith(" 1 1") for x in denied[-1].splitlines())
        assert any(x.startswith("REQUANT ") and x.endswith(" 1") for x in denied[-1].splitlines())
        assert any(x.startswith("DCT ") and x.endswith(" 1") for x in denied[-1].splitlines())
        assert any(x.startswith("HYBRID ") and x.endswith(" 1") for x in denied[-1].splitlines())
        fallback = ambient_counts(denied[-1])
        assert all(fallback[stage] for stage in ("requant", "antialias", "hybrid", "dct", "window"))
    assert any(row["intensity_lines"] for row in rows)
    intensity_control = registration.api(stock_api, "mp3float", "fltp", authored, work)
    for exe in (observed_api, san_api):
        refusal = registration.api(exe, "mp3float", "fltp", authored, work, {"VIVE_FLOAT_REFUSE": "1"})
        assert refusal[:3] == intensity_control[:3]
        assert any(line.startswith("STEREO ") and line.endswith(" 1") for line in refusal[-1].splitlines())
        assert ambient_counts(refusal[-1])["stereo"]
    denied = [registration.api(exe, "mp3float", "fltp", example, work, {"VIVE_MPA_DENY_FRAME": "1"})
              for exe in (stock_api, checked_api, san_api)]
    assert denied[0][:3] == denied[1][:3] == denied[2][:3] and denied[0][0] == 23 and not denied[0][2]
    stock_pcm = decode(stock / "ffmpeg", example, "mp3float")
    mutations = []
    for source, before, after in ((HERE / "butterfly.vive", "fp.from_bits x upper ?", "fp.from_bits x lower ?"),
                                  (HERE / "window.vive", "pcm.u32le[sample << 2] = word",
                                   "pcm.u32le[sample << 2] = word ^ 0x100"),
                                  (MPA / "requant.vive", "fp.of_word sample magnitude",
                                   "fp.of_word sample magnitude\n  sample = -sample")):
        exe = mutant(checked, work, core, args.cc, source, before, after)
        changed = decode(exe, example, "mp3float")
        different = sum(x != y for x, y in zip(changed, stock_pcm))
        assert len(changed) == len(stock_pcm) and different, source
        mutations.append(dict(source=source.name, change=after, different_pcm_bytes=different, total=len(changed)))
    imports = {}
    for kind, build in (("stock", stock), ("checked", checked)):
        nm = subprocess.check_output(["nm", "-u", build / "libavcodec/mpegaudiodec_float.o"], text=True)
        undefined = {name.lstrip("_") for name in nm.split()}
        imports[kind] = [symbol for symbol in SYMBOLS if symbol in undefined]
    assert imports == {"stock": [], "checked": list(SYMBOLS)}
    subprocess.run(["make", "-s", "SAMPLES=" + str(samples), "fate-mp3"], cwd=checked, check=True)
    fate = sorted(p.read_text().split(":", 2)[:2] for p in (checked / "tests/data/fate").glob("mp3-*.rep"))
    assert len(fate) == 8 and all(status == "0" for _, status in fate)
    report = dict(ffmpeg_revision="239f2c733de417201d7ad3b3b8b0d9b63285b2b1", float_core=args.float_revision,
                  platform=platform.platform(), cc=subprocess.check_output([args.cc, "--version"], text=True).splitlines()[0],
                  configuration=subprocess.check_output([checked / "ffmpeg", "-version"], text=True).splitlines()[2],
                  direct_asan_ubsan=direct_report, registered_imports=imports, spectral=spectra, api=rows,
                  missing_minimp3=[p.name for p in external if not p.is_file()],
                  cli_comparisons=len(inputs)*4, refusal=["first escape conversion", "first active granule", "first joint stereo", "first IMDCT", "first DCT", "first window", "frame allocation"],
                  sanitized=["registered mp3float translation unit", "checked DSP exports", "API client", "counter wrappers"],
                  fate=fate,
                  source_only_mutations=mutations)
    args.report.write_text(json.dumps(report, indent=2) + "\n")
    print(direct_report, len(rows), "public decode cases;", len(inputs)*4, "CLI comparisons;", mutations)


if __name__ == "__main__":
    main()
