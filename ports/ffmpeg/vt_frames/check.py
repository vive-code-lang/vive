"""Compare CoreVideo state and pixel transfers on an Apple device."""
import argparse
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
MAKEFILE = HERE.parent / "vt_bitstream/tests/hardware/client.mk"


def run(build):
    with tempfile.TemporaryDirectory() as tmp:
        binary = Path(tmp) / "vt-frames-client"
        recipe = (MAKEFILE.read_text().replace("vt-decode-client:", str(binary) + ":")
                  .replace("$(FF_EXTRALIBS)", "$(FF_EXTRALIBS) -framework CoreGraphics"))
        subprocess.run(["make", "-s", "-f", "Makefile", "-f", "-", str(binary),
                        f"VT_SOURCE={HERE / 'check.c'}"], input=recipe, text=True, cwd=build, check=True)
        return subprocess.check_output([binary])


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("stock", type=Path)
    cli.add_argument("checked", type=Path)
    args = cli.parse_args()
    a, b = [run(build) for build in (args.stock, args.checked)]
    if a != b:
        pos = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
        raise ValueError(f"CoreVideo observations differ at byte {pos}: {a[pos-24:pos+45]!r} / {b[pos-24:pos+45]!r}")
    print(f"Matched {a.count(b'frames ')} CoreVideo format/range pools, {a.count(b'attach ')} attachment histories "
          f"and {len(a):,} bytes of pixels and public API observations.")
