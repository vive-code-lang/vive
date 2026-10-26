"""Compare checked Layer III reorder and fixed antialias to the pinned scalar C."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parent
ROOT = PORT.parents[1]
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(PORT))
from reference import CACHE, REVISION


def between(text, first, after):
    start = text.index(first)
    return text[start:text.index(after, start)]


def oracle(src, floating):
    # Compile the pinned routines and literal tables unchanged. The fixture
    # contexts supply exactly the fields those two static routines consume.
    template = (src/"mpegaudiodec_template.c").read_text()
    common = (src/"mpegaudiodec_common.c").read_text()
    fixed = (src/"mpegaudiodec_fixed.c").read_text()
    mathops = (src/"mathops.h").read_text()
    kind = "float" if floating else "fixed"
    parts = ["""
#include <stdint.h>
#include <string.h>
#define avpriv_request_sample(...) ((void)0)
#define SBLIMIT 32
typedef struct { int sample_rate_index; } MPADecodeContext;
""", "typedef " + ("float" if floating else "int32_t") + " INTFLOAT;\n",
             "typedef struct { int block_type, switch_point, short_start, long_end; INTFLOAT sb_hybrid[576]; } GranuleDef;\n",
             "static " + between(common, "const uint8_t ff_band_size_short", "uint16_t ff_band_index_long"),
             between(template, "static void compute_band_indexes", "/* layer 1 unscaling */"),
             between(template, "static void reorder_block", "#define ISQRT2"),
             f"""
void ref_reorder_{kind}(void *data, unsigned rate, unsigned block, unsigned mixed) {{
    MPADecodeContext s = {{ .sample_rate_index = rate }};
    GranuleDef g = {{ .block_type = block, .switch_point = mixed }};
    memcpy(g.sb_hybrid, data, sizeof g.sb_hybrid);
    compute_band_indexes(&s,&g);
    reorder_block(&s,&g);
    memcpy(data, g.sb_hybrid, sizeof g.sb_hybrid);
}}
"""]
    if not floating:
        parts += ["#define USE_FLOATS 0\n#define SUINT unsigned\n#define av_always_inline inline\n",
                  between(mathops, "#ifndef MUL64", "#ifndef MULL"),
                  between(mathops, "#ifndef MULH", "#ifndef UMULH"),
                  between(fixed, "static const int32_t csa_table", '#include "mpegaudiodec_template.c"'),
                  between(template, "#ifndef compute_antialias", "static void compute_imdct"),
                  """
void ref_antialias(void *data, unsigned block, unsigned mixed) {
    MPADecodeContext s = {0};
    GranuleDef g = { .block_type = block, .switch_point = mixed };
    memcpy(g.sb_hybrid, data, sizeof g.sb_hybrid);
    compute_antialias(&s,&g);
    memcpy(data, g.sb_hybrid, sizeof g.sb_hybrid);
}
"""]
    return "\n".join(parts)


def run(a, tmp, sanitized):
    flags = [a.cc, "-std=c11", "-O2", "-I", a.runtime]
    if sanitized:
        flags += ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]
    sources = []
    for floating in (False, True):
        c = tmp/("float.c" if floating else "fixed.c")
        c.write_text(oracle(a.upstream/"libavcodec", floating))
        sources.append(c)
    for entry in ("mp3_reorder", "mp3_antialias_fixed"):
        c = tmp/(entry+".c")
        with c.open("wb") as f:
            subprocess.run([a.native_c.resolve(),"export",HERE/"spectral.vive",entry,"vive_"+entry],stdout=f,check=True)
        sources.append(c)
    exe = tmp/"spectral-check"
    subprocess.run([*flags, HERE/"spectral_probe.c", *sources, "-o", exe],check=True)
    return json.loads(subprocess.check_output([exe]))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--native-c",type=Path,default=ROOT/"core/.lake/build/bin/nativeC")
    p.add_argument("--compiler-revision",help="Git revision of the supplied nativeC build, when known.")
    p.add_argument("--upstream",type=Path,default=CACHE/("FFmpeg-"+REVISION))
    p.add_argument("--runtime",type=Path,help="Override the C runtime beside the nativeC build.")
    p.add_argument("--registered-build",type=Path,help="Pinned stock FFmpeg with fixed and floating MP3 decoders.")
    p.add_argument("--samples",type=Path,help="MP3 files and optional mp3-conformance/ BIT fixtures.")
    p.add_argument("--cc",default=os.environ.get("CC","cc"))
    p.add_argument("--sanitize",action="store_true")
    p.add_argument("--report",type=Path)
    a = p.parse_args()
    a.runtime = a.runtime or a.native_c.resolve().parents[3]/"runtime"
    if bool(a.registered_build) != bool(a.samples):
        p.error("--registered-build and --samples are used together")
    with tempfile.TemporaryDirectory(prefix="vive-mpa-spectral-") as d:
        report = {"ffmpeg_revision": REVISION, "rate_indices": list(range(9)),
                  "block_types": [0,1,2,3], "switch_point": [0,1],
                  "comparison": "Raw 576-word hybrid before and after each pinned scalar operation; fixed AA uses the pinned signed MULH.",
                  "word_inputs": ["full-width random", "signed and floating extrema", "boundary extrema"],
                  "release": run(a,Path(d),False)}
        if a.compiler_revision:
            report["compiler_revision"]=a.compiler_revision
        if a.sanitize:
            report["asan_ubsan"] = run(a,Path(d),True)
            assert report["asan_ubsan"] == report["release"]
        if a.registered_build:
            from spectral_registered_check import registered
            report["registered"] = registered(a,Path(d))
    if a.report:
        a.report.write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps(report["release"]))


if __name__ == "__main__":
    main()
