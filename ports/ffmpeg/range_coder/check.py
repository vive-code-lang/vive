"""Compare FFmpeg's registered range coder against the original private state machine."""
import argparse
from pathlib import Path
import shlex
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def wrapper(path, name, source):
    renamed = {"ff_init_range_encoder": "start_e", "ff_init_range_decoder": "start_d",
               "ff_build_rac_states": "states", "ff_rac_terminate": "finish"}
    prefix = "".join(f"#define {symbol} {name}_{suffix}\n" for symbol, suffix in renamed.items())
    path.write_text(prefix + f'''#include "{source}/libavcodec/rangecoder.c"
void {name}_put(RangeCoder *c, uint8_t *state, int bit) {{ put_rac(c,state,bit); }}
int {name}_get(RangeCoder *c, uint8_t *state) {{ return get_rac(c,state); }}
void {name}_refill(RangeCoder *c) {{ refill(c); }}
void {name}_renorm(RangeCoder *c) {{ renorm_encoder(c); }}
int {name}_count(RangeCoder *c) {{ return get_rac_count(c); }}
''')


def check(stock, source, link, cc, output=None):
    original = (stock / "src").resolve()
    with tempfile.TemporaryDirectory() as temporary:
        out = Path(temporary)
        objects = []
        for name, root in (("stock", original), ("vive", source), ("test", original)):
            if name == "test":
                unit = HERE / "check.c"
            else:
                unit = out / (name + ".c")
                wrapper(unit, name, root)
            obj = out / (name + ".o")
            flags = ["-DCONFIG_LIBVIVE_RANGE_CODER=1", "-I", link] if name == "vive" else []
            subprocess.run([cc, "-std=c17", "-O2", "-DHAVE_AV_CONFIG_H", *flags, "-I", stock, "-I", root,
                            "-I", root / "libavcodec", "-I", original, "-I", original / "libavcodec",
                            "-c", unit, "-o", obj], check=True)
            objects.append(obj)
        link_lines = subprocess.check_output(["make", "-snW", "libavcodec/libavcodec.a",
                                              "V=1", "ffmpeg_g"], cwd=stock, text=True)
        command, = (shlex.split(line) for line in link_lines.splitlines() if " -o ffmpeg_g " in line)
        command = [arg for arg in command if not (arg.startswith("fftools/") and arg.endswith(".o"))]
        command[command.index("-o") + 1] = out / "check"
        command[1:1] = [*objects, link / "libvive_range_coder.a"]
        subprocess.run(command, cwd=stock, check=True)
        if output is None:
            subprocess.run([out / "check"], check=True)
        else:
            shutil.copy2(out / "check", output)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("stock", type=Path, help="Configured FFmpeg build")
    cli.add_argument("source", type=Path, help="Patched FFmpeg source")
    cli.add_argument("--link", type=Path, required=True, help="Built range-coder headers and archive")
    cli.add_argument("--cc", default="cc")
    cli.add_argument("--output", type=Path, help="Save the executable to run on the target machine")
    a = cli.parse_args()
    check(a.stock.resolve(), a.source.resolve(), a.link.resolve(), a.cc, a.output)
