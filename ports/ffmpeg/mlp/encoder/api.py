"""Compare MLP/TrueHD AVPacket timing, drain, ownership and failure propagation."""
import argparse
from pathlib import Path
import json
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.native_probe import recipe


def clients(stock, out, checked_source, link, archive):
    upstream = (stock / "src").resolve()
    relative = Path("libavcodec/mlpenc.c")
    try:
        base = recipe(stock, Path("src") / relative, str(relative.with_suffix(".o")))
    except ValueError:
        base = recipe(stock, upstream / relative, str(relative.with_suffix(".o")))
    out.mkdir(parents=True, exist_ok=True)
    wrappers = ["-Dff_alloc_packet=mlpe_test_packet", "-Dff_af_queue_add=mlpe_test_queue",
                "-Dff_lpc_init=mlpe_test_lpc"]
    driver = out / "driver.o"
    cmd = list(base)
    cmd[cmd.index("-o") + 1] = driver
    cmd[cmd.index("-MF") + 1] = driver.with_suffix(".d")
    cmd[-1] = HERE / "api.c"
    subprocess.run(cmd, cwd=stock, check=True)
    binaries = []
    for name, source in (("stock", upstream / relative), ("vive", checked_source)):
        obj = out / (name + ".o")
        cmd = list(base)
        cmd[cmd.index("-o") + 1] = obj
        cmd[cmd.index("-MF") + 1] = obj.with_suffix(".d")
        cmd[-1] = source
        cmd[1:1] = [*wrappers, "-I", upstream / "libavcodec"]
        libs = []
        if name == "vive":
            cmd[1:1] = ["-DCONFIG_LIBVIVE_MLP_ENCODE=1", "-I", link]
            libs.append(archive)
        subprocess.run(cmd, cwd=stock, check=True)
        binary = out / name
        cmd = recipe(stock, "libavcodec/libavcodec.a", "ffprobe_g")
        cmd = [arg for arg in cmd if not (arg.startswith("fftools/") and arg.endswith(".o"))]
        cmd[cmd.index("-o") + 1] = binary
        cmd[1:1] = [driver, obj, *libs]
        subprocess.run([*cmd, "-lm"], cwd=stock, check=True)
        binaries.append(binary)
    return binaries


def compare(stock, checked):
    checks = []
    for codec in ("mlp", "truehd"):
        profiles = [(profile, cpu, mode, 19, 13, 0) for profile in (0, 1, 2, 3)
                    for cpu, mode in ((0,0), (1,0), (1,1), (1,2), (1,3))]
        profiles += [(0, 1, 0, n, tail, 0) for n, tail in ((0,0), (1,1), (8,0), (9,1), (16,0))]
        profiles += [(p,1,0,0,0,0) for p in (5,6,7)]
        profiles += [(0,1,0,16,0,fault) for fault in (1,2,3)]
        for profile in profiles:
            args = [codec, *map(str, profile)]
            a, b = [subprocess.run([exc, *args], capture_output=True) for exc in (stock, checked)]
            assert a.returncode == b.returncode == 0, (args, a.returncode, b.returncode, a.stderr, b.stderr)
            assert a.stdout == b.stdout, args
            checks.append((codec, *profile, len(b.stdout)))
        # The pinned encoder consumes a negative fit order on this reallocation
        # path. The checked lifecycle returns the allocator's error to its caller.
        args = [codec, "0", "1", "0", "16", "0", "4"]
        result = subprocess.run([checked, *args], capture_output=True)
        assert result.returncode == 0 and b"injected -12 " in result.stdout, (args, result.stderr, result.stdout[-200:])
        checks.append((codec, "LPC resize ENOMEM"))
    return checks


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("stock", type=Path)
    cli.add_argument("candidate", type=Path)
    cli.add_argument("out", type=Path)
    args = cli.parse_args()
    candidate = args.candidate.resolve()
    programs = clients(args.stock.resolve(), args.out.resolve(), candidate/"libavcodec/mlpenc.c",
                       candidate/"link", candidate/"link/libvive_mlp_encode.a")
    print(json.dumps(compare(*programs)))
