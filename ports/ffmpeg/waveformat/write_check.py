"""Compare the public RIFF WAVEFORMAT writer against pristine FFmpeg and its native-layout correction."""
import argparse
from pathlib import Path
import shlex
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "upstream"))
from avclient import client_link


def compile_writer(build, source, obj, includes=()):
    unit = "libavformat/riffenc.o"
    lines = subprocess.check_output(["make", "-snB", "V=1", unit], cwd=build, text=True).splitlines()
    cmd = shlex.split(next(l for l in lines if " -o " + unit + " " in l))
    cmd[cmd.index("-o") + 1] = obj
    cmd = [source if str(v).endswith("/riffenc.c") else obj.with_suffix(".d")
           if str(v).endswith("/riffenc.d") else v for v in cmd]
    cmd[1:1] = ["-I", (build / "src/libavformat").resolve(), *[v for path in includes for v in ("-I", path)]]
    subprocess.run(cmd, cwd=build, check=True)


def client(build, exe, objects=()):
    source = (build / "src").resolve()
    cmd = client_link(build)
    at = cmd.index("ffprobe_g")
    cmd[at:at + 1] = [exe, "-std=c11", "-I", build, "-I", source, "-I", source / "compat/stdbit",
                       HERE / "write_probe.c", *objects]
    subprocess.run(cmd, cwd=build, check=True)
    return exe


def equal(label, reference, actual):
    a, b = reference.split(b"case ")[1:], actual.split(b"case ")[1:]
    assert a and len(a) == len(b)
    for x, y in zip(a, b):
        if x != y:
            i = next((i for i, (u, v) in enumerate(zip(x, y)) if u != v), min(len(x), len(y)))
            raise ValueError((label, x.splitlines()[0], i, x[i:i + 80], y[i:i + 80]))
    return len(a)


def check(stock, candidate, out, objects=()):
    out.mkdir(parents=True, exist_ok=True)
    original = client(stock, out / "pristine-waveformat")
    surface = client(candidate, out / "surface-waveformat", objects)
    standard = equal("native writer", subprocess.check_output([original]), subprocess.check_output([surface]))
    # The unmodified writer serializes the inactive channel-mask union member in
    # relaxed mode. Only that call path needs a corrected independent reference.
    unit = (stock / "src/libavformat/riffenc.c").resolve().read_text()
    old = "int write_channel_mask = !(flags & FF_PUT_WAV_HEADER_SKIP_CHANNELMASK)"
    assert unit.count(old) == 1
    corrected = out / "riffenc.c"
    corrected.write_text(unit.replace(old, "int write_channel_mask = par->ch_layout.order == AV_CHANNEL_ORDER_NATIVE && "
                                      "!(flags & FF_PUT_WAV_HEADER_SKIP_CHANNELMASK)"))
    obj = out / "riffenc-native-layout.o"
    compile_writer(stock, corrected, obj)
    safe = client(stock, out / "corrected-waveformat", [obj])
    proof = subprocess.check_output([original, "observe"])
    assert proof.count(b"low pointer bits") == 2
    custom = equal("native-layout correction", subprocess.check_output([safe, "custom"]),
                   subprocess.check_output([surface, "custom"]))
    print(f"{standard} ordinary AVIO writer histories matched pristine FFmpeg; "
          f"{custom} custom layouts matched the native-layout correction")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--object", action="append", type=Path, default=[])
    a = parser.parse_args()
    check(a.stock.resolve(), a.candidate.resolve(), a.out.resolve(), [p.resolve() for p in a.object])
