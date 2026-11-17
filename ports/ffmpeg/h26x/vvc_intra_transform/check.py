"""Compare a registered FFmpeg VVC transform build with an unpatched source tree."""
import argparse
from pathlib import Path
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent


def bridge(directory, name, source, require_checked=False):
    src = source / "libavcodec/vvc/intra.c"
    feature = "(void)checked_vvc_itransform;" if require_checked else ""
    (directory / f"{name}.c").write_text(f'''\
#define ff_vvc_palette_derive_scale {name}_palette
#define ff_vvc_reconstruct {name}_reconstruct
#include "{src}"
void {name}_transform(VVCLocalContext *, TransformUnit *, int);
void {name}_transform(VVCLocalContext *lc, TransformUnit *tu, int channel)
{{
    {feature}
    itransform(lc, tu, channel);
}}
''')


def run(stock, source, build, link, stock_control):
    with tempfile.TemporaryDirectory(prefix="vvc-transform-") as td:
        tmp = Path(td)
        bridge(tmp, "stock", stock)
        bridge(tmp, "candidate", source, require_checked=not stock_control)
        # Reuse FFmpeg's configured compiler and native linker flags.
        mk = tmp / "probe.mk"
        options = f'-I"{link}"' if link else ""
        library = f'"{link}/libvive_vvc_intra_transform.a"' if link else ""
        checked = "" if stock_control else "-DCONFIG_LIBVIVE_VVC_RECONSTRUCTION_TRANSFORM=1"
        mk.write_text(f'''\
.PHONY: vvc-transform-probe
vvc-transform-probe:
\t$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"{stock}" -c "{tmp}/stock.c" -o "{tmp}/original.o"
\t$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"{source}" -I"{stock}" -I"{stock}/libavcodec/vvc" {options} {checked} -c "{tmp}/candidate.c" -o "{tmp}/candidate.o"
\t$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"{stock}" -c "{HERE}/check.c" -o "{tmp}/check.o"
\t$(LD) $(LDFLAGS) $(LDEXEFLAGS) -o "{tmp}/probe" "{tmp}/check.o" "{tmp}/original.o" "{tmp}/candidate.o" {library} $(FF_EXTRALIBS)
''')
        subprocess.run(["make", "-s", "-f", "Makefile", "-f", mk, "vvc-transform-probe"], cwd=build, check=True)
        subprocess.run([tmp / "probe"], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path, help="Unmodified FFmpeg 8.1.1 source")
    parser.add_argument("source", type=Path, help="Patched FFmpeg source")
    parser.add_argument("build", type=Path, help="Configured native build with the VVC decoder")
    parser.add_argument("--link", type=Path, help="Generated adapter headers and Surface archive")
    parser.add_argument("--stock-control", action="store_true", help="Exercise the probe against two stock copies")
    a = parser.parse_args()
    run(a.stock.resolve(), a.source.resolve(), a.build.resolve(), a.link.resolve() if a.link else None, a.stock_control)
