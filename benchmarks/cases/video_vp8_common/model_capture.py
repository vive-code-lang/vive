"""Add two observation calls to a temporary copy of the pinned VP8 decoder."""
import argparse
import subprocess
from pathlib import Path

parser = argparse.ArgumentParser()
parser.add_argument("source", type=Path)
parser.add_argument("build", type=Path)
parser.add_argument("vectors", type=Path)
parser.add_argument("work", type=Path)
parser.add_argument("output", type=Path)
args = parser.parse_args()
args.work.mkdir(parents=True, exist_ok=True)
source = (args.source / "libavcodec/vp8.c").read_text()
before = "    s->update_last = s->keyframe || vp89_rac_get(c);\n\n    vp78_update_probability_tables(s);"
after = "    if ((s->mbskip_enabled = vp89_rac_get(c)))\n        s->prob->mbskip = vp89_rac_get_uint(c, 8);"
assert source.count(before) == source.count(after) == 1
source = source.replace(before, before.replace("    vp78_update", "    extern void bench_vp8_model_begin(VP8Context *);\n    bench_vp8_model_begin(s);\n    vp78_update"))
source = source.replace(after, after + "\n    extern void bench_vp8_model_end(VP8Context *);\n    bench_vp8_model_end(s);")
observer = args.work / "vp8-model.c"
observer.write_text(source)
binary = args.work / "vp8-model-capture"
subprocess.run(["cc", "-O2", "-DHAVE_AV_CONFIG_H", "-I", args.build, "-I", args.source, "-I", args.source / "libavcodec",
                observer, Path(__file__).with_name("model_capture.c"), args.build / "libavcodec/libavcodec.a",
                args.build / "libavutil/libavutil.a", "-lm", "-lz", "-pthread", "-o", binary], check=True)
subprocess.run([binary, args.vectors / "vp80-00-comprehensive-002.ivf",
                args.vectors / "vp80-03-segmentation-1408.ivf", args.output / "models.bin",
                args.output / "model-tables.bin"], check=True)
table = (args.output / "model-tables.bin").read_bytes()
(args.output / "model-tables.inc").write_text(
    "// FFmpeg n8.1.1 VP8 token update and default probabilities. LGPL-2.1-or-later.\n"
    + "\n".join("    " + ",".join(map(str, table[i:i + 24])) + "," for i in range(0, len(table), 24)) + "\n")
