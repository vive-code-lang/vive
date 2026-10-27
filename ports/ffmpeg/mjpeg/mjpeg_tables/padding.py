"""Compare real decoder Huffman state under controlled compiler stack initializers."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avutil.rational.build import recipe
from mjpeg.mjpeg_tables.check import build


def observe(product, directory, markers, initializer):
    obj = directory/(initializer+".o")
    target = "libavcodec/mjpegdec.o"
    flags = recipe(product, "src/libavcodec/mjpegdec.c", target, " -o "+target+" ")
    flags.insert(1, "-ftrivial-auto-var-init="+initializer)
    for option, value in (("-o", obj), ("-MF", obj.with_suffix(".d")), ("-MT", obj)):
        flags[flags.index(option)+1] = str(value)
    subprocess.run(flags, cwd=product, check=True)
    exe = obj.with_suffix(".client")
    build(product, exe, False, obj)
    raw = obj.with_suffix(".raw")
    trace = subprocess.check_output([exe, markers, raw])
    return trace, raw.read_bytes()


def differences(first, second):
    assert len(first) == len(second) and len(first) % 2048 == 0
    changed = [i for i, (a, b) in enumerate(zip(first, second)) if a != b]
    # vaapi_mjpeg.c copies the first two DC and AC tables, 12 or 162 symbols each.
    vaapi = [i for i in changed if (i % 2048)//256 in (0, 1, 4, 5)
             and i % 256 < (12 if (i % 2048)//256 < 4 else 162)]
    return dict(snapshots=len(first)//2048, raw_bytes=len(first), differing_bytes=len(changed),
                differing_snapshots=len({i//2048 for i in changed}),
                differing_vaapi_slots=len(vaapi), differing_vaapi_snapshots=len({i//2048 for i in vaapi}))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "fixed", "checked", "markers", "work"):
        p.add_argument("--"+name, type=Path, required=True)
    a = p.parse_args()
    report = {}
    defined = {}
    reference = None
    for name, product in (("stock", a.stock), ("fixed", a.fixed), ("checked", a.checked)):
        d = a.work.resolve()/name
        d.mkdir(parents=True, exist_ok=True)
        samples = []
        for initializer in ("zero", "pattern"):
            trace, raw = observe(product.resolve(), d, a.markers.resolve(), initializer)
            if reference is None:
                reference = trace
            assert trace == reference
            samples.append(raw)
        result = differences(*samples)
        assert bool(result["differing_bytes"]) == (name=="stock")
        if name != "stock":
            defined[name] = samples[0]
        report[name] = result
    assert defined["fixed"] == defined["checked"]
    report["fixed_matches_checked_bytes"] = len(defined["fixed"])
    report["semantic_trace_bytes"] = len(reference)
    (a.work/"summary.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps(report))
