"""Compare the registered LV2 host with FFmpeg 8.1.1 using a real Lilv bundle."""
import argparse
from dataclasses import dataclass
import json
import os
from pathlib import Path
import re
import struct
import subprocess

from .build import ROOTS
from .fixture import PREFIX, build_bundle, build_upstream_amp


@dataclass(frozen=True)
class Case:
    name: str
    plugin: str
    inputs: int
    outputs: int
    samples: int
    options: str = ""
    frame: int = 19
    rate: int = 1024
    gain: float | None = 1
    bias: float = 0
    limit: int | None = None
    source_samples: int | None = None
    split: bool = False
    commands: str = ""
    diagnostic: str = ""
    long_option: bool = False


def cases():
    return [
        Case("mono-default", "gain", 1, 1, 101, gain=1.5, bias=-.25),
        Case("aliases-and-tokenization", "gain", 1, 1, 127,
             "c= gain=0||missing=3 |gain=3=b|bias=.5", frame=11, gain=3, bias=.5,
             diagnostic="Unknown option: <missing>"),
        Case("controls-long", "gain", 1, 1, 65, "controls=bias=-.125|gain=garbage", frame=7,
             gain=0, bias=-.125, long_option=True),
        Case("effect-clock", "gain", 1, 1, 33, "s=19:n=1:d=0", frame=9, rate=32000,
             gain=1.5, bias=-.25),
        Case("shared-input", "gain", 1, 1, 91, "c=gain=.25|bias=0", frame=13, gain=.25, split=True),
        Case("stereo", "stereo", 2, 2, 129, "controls=gain=-.5|bias=.25", frame=17, rate=44101,
             gain=-.5, bias=.25),
        Case("expand", "expand", 1, 2, 53, "c=gain=2", frame=11, gain=2),
        Case("three-channels", "three", 3, 3, 103, frame=32, rate=8001),
        Case("meter-passthrough", "meter", 1, 1, 119, frame=17),
        Case("optional-unknown", "optional", 1, 1, 97, frame=11),
        Case("fixed-blocks", "fixed", 1, 1, 8203, frame=127, rate=48000, gain=1.5, bias=-.25),
        Case("power-blocks", "power", 1, 1, 6137, frame=97, rate=44100, gain=1.5, bias=-.25),
        Case("bounded-blocks", "bounded", 1, 1, 5001, frame=101, rate=32000, gain=1.5, bias=-.25),
        Case("command", "gain", 1, 1, 97, frame=8, gain=None,
             commands="0.015 lv2@fx gain 2;0.035 lv2@fx missing 1;0.05 lv2@fx bias 0",
             diagnostic="Unknown option: <missing>"),
        Case("frame-source", "source", 0, 2, 0, "sample_rate=997:nb_samples=19:duration=0.061",
             gain=1.5, bias=-.25, source_samples=76, long_option=True),
        Case("unlimited-source", "source", 0, 2, 0, "s=8000:n=7:c=gain=-2|bias=.25",
             gain=-2, bias=.25, limit=3, source_samples=21),
        Case("empty-source", "plain", 0, 1, 0, "s=32:n=13:d=0", source_samples=0),
        Case("single-block-source", "plain", 0, 1, 0, "s=1:n=1:d=0.000001", source_samples=1),
        Case("default-clock", "plain", 0, 1, 0, limit=2, source_samples=2048),
        Case("held-stereo", "stereo", 2, 2, 177, "c=gain=.125|bias=1.375", frame=23, rate=63997,
             gain=.125, bias=1.375),
        Case("held-source", "source", 0, 2, 0, "s=28111:n=37:d=0.005:c=gain=-.625|bias=.375",
             gain=-.625, bias=.375, source_samples=148),
        Case("held-nonfinite", "gain", 1, 1, 41, "c=gain=NaN", frame=9, gain=None),
    ]


def sample(i, channel):
    return ((i * 13 + channel * 3) % 31 - 15) / 32


def pcm(values):
    return b"".join(struct.pack("<f", v) for v in values)


def expected(case):
    if case.gain is None:
        return None
    if case.plugin == "meter":
        return pcm(sample(i, 0) for i in range(case.samples))
    n = case.samples if case.inputs else case.source_samples
    output = []
    for i in range(n):
        for lane in range(case.outputs):
            x = sample(i, (lane + 1) % case.inputs) if case.inputs else (i % 17 - 8) / 16
            output.append(x * case.gain + case.bias + lane * .125)
    return pcm(output)


def graph(case):
    option = "plugin" if case.long_option else "p"
    uri = (PREFIX + case.plugin).replace(":", r"\:")
    host = f"lv2@fx={option}='{uri}'" + (":" + case.options if case.options else "")
    if not case.inputs:
        return host + "[out]"
    before = f"[0:a]asetnsamples=n={case.frame}:p=0"
    if case.commands:
        before += f",asendcmd=c='{case.commands}'"
    if case.split:
        return (before + ",aformat=sample_fmts=fltp,asplit=2[one][two];[one]" + host +
                f"[out];[two]asetnsamples=n={case.samples + 1}:p=0,anullsink")
    return before + "," + host + "[out]"


def render(exe, case, tmp, bundle, crc=False, auto=True, graph_text=None):
    trace = tmp / ("lilv-" + exe.parent.name + ".txt")
    trace.unlink(missing_ok=True)
    args = [exe, "-hide_banner", "-nostdin", "-loglevel", "info"]
    if not auto:
        args.append("-noauto_conversion_filters")
    if case.inputs:
        data = tmp / "source.f32"
        data.write_bytes(pcm(sample(i, c) for i in range(case.samples) for c in range(case.inputs)))
        args += ["-f", "f32le", "-ar", str(case.rate), "-ac", str(case.inputs), "-i", data]
    args += ["-filter_complex", graph_text or graph(case), "-map", "[out]"]
    if case.limit is not None:
        args += ["-frames:a", str(case.limit)]
    args += ["-c:a", "pcm_f32le", "-f", "framecrc" if crc else "f32le", "pipe:1"]
    env = os.environ | {"LV2_PATH": str(bundle), "VIVE_LV2_TRACE": str(trace)}
    result = subprocess.run(args, env=env, capture_output=True)
    return result, trace.read_text().splitlines() if trace.exists() else []


def checked_pair(a, b, what):
    if a != b:
        if isinstance(a, bytes):
            i = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
            raise AssertionError(f"{what}: byte {i}, {a[i:i+8].hex()} vs {b[i:i+8].hex()} "
                                 f"(sizes {len(a)} and {len(b)})")
        raise AssertionError(f"{what}: {a!r} vs {b!r}")


def roots(build):
    obj = build / "libavfilter/af_lv2.o"
    lines = subprocess.check_output(["nm", "-u", obj], text=True).splitlines()
    return sorted(n for l in lines if l.split() and (n := l.split()[-1].lstrip("_")).startswith("vive_lv2_"))


def upstream_amp(stock, candidate, work, cc, lv2_source):
    bundles = build_upstream_amp(work / "upstream-bundles", cc, lv2_source)
    case = Case("eg-amp", "eg-amp", 1, 1, 173, frame=17, rate=8000)
    rows = []
    for gain in ("0", "6.25", "-95"):
        graph_text = (r"[0:a]asetnsamples=n=17:p=0,lv2=p='http\://lv2plug.in/plugins/eg-amp':c=gain=" +
                      gain + "[out]")
        row = {"gain_db": gain}
        for crc in (False, True):
            (a, _), (b, _) = [render(exe, case, work, bundles, crc=crc, graph_text=graph_text)
                              for exe in (stock, candidate)]
            if a.returncode or b.returncode:
                raise RuntimeError((a.stderr + b.stderr).decode())
            checked_pair(a.stdout, b.stdout, "upstream eg-amp")
            if crc:
                row["frames"] = sum(l.startswith(b"0,") for l in b.stdout.splitlines())
            else:
                assert len(b.stdout) == case.samples * 4
                if gain == "0":
                    checked_pair((work / "source.f32").read_bytes(), b.stdout, "eg-amp unity")
                if gain == "-95":
                    assert all(x == 0 for x, in struct.iter_unpack("<f", b.stdout))
                row["bytes"] = len(b.stdout)
        rows.append(row)
    return rows


def run(stock, candidate, work, cc, lv2_source=None):
    work.mkdir(parents=True, exist_ok=True)
    bundle = build_bundle(work / "bundles", cc)
    imports = sorted("vive_" + root for names in ROOTS.values() for root in names)
    checked_pair([], roots(stock.parent), "stock imports")
    checked_pair(imports, roots(candidate.parent), "registered checked imports")
    help_text = [subprocess.run([exe, "-hide_banner", "-h", "filter=lv2"], capture_output=True, check=True).stdout
                 for exe in (stock, candidate)]
    checked_pair(*help_text, "public filter flags/options")
    receipt = {"checked_imports": imports, "cases": [], "errors": []}
    for case in cases():
        observations = []
        for crc in (False, True):
            collected = [render(exe, case, work, bundle, crc=crc) for exe in (stock, candidate)]
            (a, ta), (b, tb) = collected
            if a.returncode or b.returncode:
                raise RuntimeError(f"{case.name}: {a.returncode}/{b.returncode}\n" + (a.stderr+b.stderr).decode())
            checked_pair(a.stdout, b.stdout, f"{case.name}, {'FRAMECRC' if crc else 'F32LE'}")
            checked_pair(ta, tb, case.name + " Lilv callbacks")
            runs = [line for line in tb if line.startswith("run ")]
            if not any("features=31" in line for line in tb) or any("ok=1" not in line for line in runs):
                raise AssertionError(f"{case.name}: feature/atom lifecycle {tb}")
            if not tb[-2:] == [f"deactivate {case.plugin} active=1", f"cleanup {case.plugin} active=0"]:
                raise AssertionError(f"{case.name}: teardown {tb}")
            if case.diagnostic:
                for r in (a, b):
                    assert case.diagnostic.encode() in r.stderr, (case.name, r.stderr)
            if not crc:
                oracle = expected(case)
                if oracle is not None: checked_pair(oracle, b.stdout, case.name+" independent samples")
                if case.plugin in ("power", "fixed", "bounded"):
                    assert any(" n=4096 " in line for line in runs), runs
                if case.split:
                    assert any(" alias=0 " in line for line in runs), runs
                if case.commands:
                    assert any("gain=0x1p+1" in line for line in runs), runs
                observations = [len(b.stdout), [int(re.search(r" n=(\d+) ", r)[1]) for r in runs],
                                sorted(set(int(re.search(r" alias=(\d+) ", r)[1]) for r in runs))]
            else:
                frames = sum(l.startswith(b"0,") for l in b.stdout.splitlines())
        receipt["cases"].append({"name": case.name, "bytes": observations[0], "plugin_blocks": observations[1],
                                 "inplace": observations[2], "frames": frames})

    errors = [
        (Case("missing", "no-such-plugin", 0, 1, 0, limit=1), True, "not found"),
        (Case("instantiate", "fail", 0, 1, 0, limit=1), True, "Failed to instantiate"),
        (Case("unsupported-feature", "unsupported", 0, 1, 0, limit=1), True, "Failed to instantiate"),
        (Case("invalid-uri", "", 0, 1, 0, limit=1), True, "Invalid plugin URI"),
        (Case("omitted-uri", "", 0, 1, 0, limit=1), True, "Invalid plugin URI"),
        (Case("no-direction", "invalid", 0, 1, 0, limit=1), True, "Invalid argument"),
        (Case("syntax", "gain", 1, 1, 17, "c=gain"), True, "Invalid syntax."),
        (Case("source-help", "plain", 0, 1, 0, "c=help"), True, "does not have any input controls"),
        (Case("effect-help", "gain", 1, 1, 17, "controls=help"), True, "following input controls"),
        (Case("refused-format", "gain", 1, 1, 19), False, "conversion"),
        (Case("rate", "source", 0, 2, 0, "s=0"), True, "out of range"),
        (Case("samples", "source", 0, 2, 0, "n=0"), True, "out of range"),
        (Case("duration", "source", 0, 2, 0, "d=-2"), True, "out of range"),
    ]
    for case, auto, reason in errors:
        override = {"invalid-uri": "lv2@fx=p=relative[out]", "omitted-uri": "lv2[out]"}.get(case.name)
        (a, ta), (b, tb) = [render(exe, case, work, bundle, auto=auto, graph_text=override)
                            for exe in (stock, candidate)]
        checked_pair(a.returncode, b.returncode, case.name + " exit")
        checked_pair(a.stdout, b.stdout, case.name + " output")
        checked_pair(ta, tb, case.name + " lifecycle")
        if reason.encode() not in a.stderr or reason.encode() not in b.stderr:
            raise AssertionError(f"{case.name}: {a.stderr.decode()}\n{b.stderr.decode()}")
        if case.name == "effect-help":
            for symbol in (b"gain", b"bias"):
                pattern = re.compile(symbol + rb"\t\t<float>[^\n]+")
                checked_pair(pattern.search(a.stderr)[0], pattern.search(b.stderr)[0], "control bounds and default")
        if not a.returncode and not case.name.endswith("-help"):
            raise AssertionError(f"{case.name}: expected failure")
        receipt["errors"].append({"name": case.name, "exit": b.returncode})
    if lv2_source:
        receipt["upstream_eg_amp"] = upstream_amp(stock, candidate, work, cc, lv2_source)
    (work / "qualification.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(f"{len(receipt['cases'])} F32LE/FRAMECRC pairs, {sum(c['bytes'] for c in receipt['cases'])} PCM bytes, "
          f"{sum(c['frames'] for c in receipt['cases'])} frame records, {len(errors)} refused/help cases, "
          f"{len(imports)} registered checked imports")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--cc", default="clang")
    parser.add_argument("--upstream-lv2", type=Path, help="also test eg-amp from an LV2 1.18.10 source tree")
    args = parser.parse_args()
    run(args.stock.resolve(), args.candidate.resolve(), args.work.resolve(), args.cc, args.upstream_lv2)
