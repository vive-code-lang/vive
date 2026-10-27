"""Compare the complete registered chomp and dump_extra packet paths."""
import argparse
import json
import platform
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from bsf import check, custody_check
from reference import REVISION


def run(exe, *args):
    proc = subprocess.run([exe, *args], capture_output=True, check=True, timeout=45)
    if b"Sanitizer" in proc.stderr or b"runtime error:" in proc.stderr:
        raise AssertionError(proc.stderr)
    diagnostics = re.sub(rb"@ 0x[0-9a-fA-F]+", b"@ ADDRESS", proc.stderr)
    return proc.stdout.decode().splitlines(), diagnostics.decode().splitlines()


def imports(build):
    result = {}
    for name in ("chomp", "dump_extradata"):
        out = subprocess.check_output(["nm", "-u", build / f"libavcodec/bsf/{name}.o"], text=True)
        result[name] = sorted(line.split()[-1].lstrip("_") for line in out.splitlines() if line.split())
    return result


def changed_packet(core, checked, work, cc, entry, decision, replacement):
    source = (HERE.parent / "packet.vive").read_text()
    assert source.count(decision) == 1
    mutant = work / "changed.vive"
    mutant.write_text(source.replace(decision, replacement))
    c = mutant.with_suffix(".c")
    with c.open("wb") as f:
        subprocess.run([core / ".lake/build/bin/nativeC", "export", mutant, entry, "vive_" + entry], stdout=f, check=True)
    obj = c.with_suffix(".o")
    subprocess.run([cc, "-std=c11", "-fPIC", "-O3", "-I", core / "runtime", "-c", c, "-o", obj], check=True)
    return check.client(checked, work, replacements=[obj], fixture="acceptance/probe.c")


def qualify(args, tmp):
    stock, checked, core = args.stock_build.resolve(), args.vive_build.resolve(), args.core.resolve()
    for d in ("san", "chomp", "freq", "dump", "existing"):
        (tmp / d).mkdir()
    objects = check.checked_objects(checked, tmp / "san", core / "runtime", args.cc)
    clients = [check.client(stock, tmp, fixture="acceptance/probe.c"),
               check.client(checked, tmp, fixture="acceptance/probe.c"),
               check.client(checked, tmp / "san", instrumentation=objects, fixture="acceptance/probe.c")]
    rows, diagnostics = run(clients[0])
    assert all(run(exe) == (rows, diagnostics) for exe in clients[1:])
    expected_chomp, _ = run(clients[0], "chomp-control")
    assert all(run(exe, "chomp-control")[0] == expected_chomp for exe in clients[1:])
    chomp_mutant = changed_packet(core, checked, tmp / "chomp", args.cc, "bsf_chomp",
                                  "eq byte 0 -> trim done", "eq byte 0 -> done done")
    changed, _ = run(chomp_mutant, "chomp-control")
    assert expected_chomp == ["chomp size=1 bytes=61"] and changed == ["chomp size=3 bytes=610000"]
    expected_freq, _ = run(clients[0], "freq-control")
    assert all(run(exe, "freq-control")[0] == expected_freq for exe in clients[1:])
    freq_mutant = changed_packet(core, checked, tmp / "freq", args.cc, "bsf_prefix",
                                 "eq frequency 1 -> active keyframe_mode", "eq frequency 1 -> unchanged keyframe_mode")
    changed_freq, _ = run(freq_mutant, "freq-control")
    assert expected_freq == ["dump_extra=freq=all size=5 bytes=4500610000"]
    assert changed_freq == ["dump_extra=freq=all size=3 bytes=610000"]

    probes = [check.client(stock, tmp / "existing"), check.client(checked, tmp / "existing"),
              check.client(checked, tmp / "san", instrumentation=objects)]
    bulk, stderr = run(probes[0])
    assert all(run(exe) == (bulk, stderr) for exe in probes[1:])
    cases = {}
    for case in ("chomp", "duplicate", "nonkey", "rewrite", "allocate", "props"):
        ordinary, _ = custody_check.probe(probes[0], case)
        assert all(custody_check.probe(exe, case)[0] == ordinary for exe in probes[1:])
        cases[case] = ordinary
    altered, _ = custody_check.probe(custody_check.changed(core, checked, tmp / "dump", args.cc), "source-forward")
    assert "bytes=12 reused=1" in altered and "bytes=17 reused=0" in cases["rewrite"]

    stock_imports, vive_imports = imports(stock), imports(checked)
    for name, symbol in (("chomp", "vive_bsf_filter_chomp"), ("dump_extradata", "vive_bsf_filter_dump")):
        assert {symbol, "ff_vive_bsf_run"} <= set(vive_imports[name])
        assert "ff_bsf_get_packet_ref" not in vive_imports[name] and symbol not in stock_imports[name]
    fate = sorted((stock / "src/tests/fate").glob("*.mak"))
    explicit = [f.name for f in fate if re.search(r"\b(?:chomp|chomp_bsf|dump_extra|dump_extradata|dump_extradata_bsf)\b",
                                                 f.read_text(), re.IGNORECASE)]
    return dict(ffmpeg=REVISION, component_source=args.vive_revision, compiler_and_runtime=args.core_revision,
                host=platform.system(), architecture=platform.machine(),
                cc=subprocess.check_output([args.cc, "--version"], text=True).splitlines()[0],
                variants=["pristine", "Vive production", "Vive registered callbacks and generated procedures with ASan/UBSan"],
                public_api=rows, rejected_options_stderr=diagnostics, bulk=bulk, custody=cases,
                source_only_changes={"chomp": [*expected_chomp, *changed], "frequency": [*expected_freq, *changed_freq],
                                     "dump_extra": [cases["rewrite"], altered]},
                caller_imports={"pristine": stock_imports, "vive": vive_imports},
                fate={"upstream_make_fragments": len(fate), "fragments_naming_either_filter": explicit},
                ffmpeg_cli=check.commands(stock/"ffmpeg", checked/"ffmpeg", args.reference.resolve(), tmp))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock-build", "vive-build", "core", "reference", "report"):
        p.add_argument("--" + name, type=Path, required=True)
    p.add_argument("--vive-revision", required=True)
    p.add_argument("--core-revision", required=True)
    p.add_argument("--cc", default="cc")
    args = p.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        report = qualify(args, Path(tmp))
    args.report.write_text(json.dumps(report, indent=2) + "\n")
    print(f"{len(report['public_api'])} lifecycle observations, {len(report['custody'])} public custody paths and eight file/pipe commands matched")
