"""Qualify the packet resource transitions through FFmpeg's public AVBSF API."""
import argparse
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from bsf import check
from reference import REVISION

SOURCE = HERE / "custody.vive"


def local_source(tmp):
    return SOURCE.read_text().replace("import movsub.vive", "import " + os.path.relpath(HERE / "movsub.vive", tmp))


def checker(native, tmp):
    program = local_source(tmp)
    cases = {
        "received input abandoned": ("proc bad in packet:BsfInput ok - err -\n  return ok\nend", "must be vacant"),
        "forwarded input reused": ("proc bad in packet:BsfInput ok - err -\n  call forward packet -> again again\n"
                                  "again: call forward packet ?\n  return ok\nend", "not definitely live"),
        "allocation published without properties": ("proc bad in packet:BsfInput out:BsfAllocated policy:word why?:word ok packet policy err = why\n"
                                                   "  call fill<BsfInline> packet out policy why else retained\n  return ok\nretained: return err\nend", "BsfPropsCopied"),
        "copied output released as allocation": ("proc bad in out:BsfWithProperties ok - err -\n  call release_output<BsfDataOnly> out ?\n  return ok\nend", "BsfDataOnly"),
        "allocated output released twice": ("proc bad in out:BsfAllocated ok - err -\n  call release_output<BsfDataOnly> out -> again again\n"
                                           "again: call release_output<BsfDataOnly> out ?\n  return ok\nend", "not definitely live"),
        "heap packet released as inline payload": ("proc bad in packet:BsfDetached ok - err -\n  call release_input packet ?\n  return ok\nend", "BsfInline"),
        "caller shell freed as heap packet": ("proc bad in packet:BsfInput ok - err -\n  call free_input packet ?\n  return ok\nend", "BsfHeap"),
        "heap acquisition minted as caller slot": ("proc bad in p?:BsfInput n?:word why?:word ok p n err why\n"
                                                   "  call acquire_heap p n why else failed\n  return ok\nfailed: return err\nend", "BsfHeap"),
    }
    src = tmp / "invalid.vive"
    result = {}
    def reject(case, entry, expected, trust):
        run = subprocess.run([native, "export", src, entry, "vive_bad", "--trust-foreign-module", trust], capture_output=True)
        reason = run.stderr.decode().strip().replace(str(src), "fixture.vive")
        assert run.returncode and expected.lower() in reason.lower(), (case, reason)
        result[case] = reason
    for case, (bad, expected) in cases.items():
        src.write_text(program + "\n" + bad + "\n")
        reject(case, "bsf_filter_chomp", expected, src)
    src.write_text(program.replace("else discard_allocation", "else failed"))
    reject("property refusal loses its allocation", "bsf_filter_dump", "ownership", src)
    src.write_text("import " + os.path.relpath(SOURCE, tmp) + "\nproc fake in h:word p?:BsfInput ok p err -\n"
                   "  pack p h\n  return ok\nend\n")
    reject("untrusted client mints packet", "bsf_filter_dump", "private to its module", SOURCE)
    return result


def changed(core, build, tmp, cc):
    # Change only the checked decision: always transfer the original, even when the prefix is missing.
    src = tmp / "always-forward.vive"
    src.write_text(local_source(tmp).replace("eq prefix 0 -> reuse rewrite", "eq prefix 0 -> reuse reuse"))
    c, obj = tmp / "forward.c", tmp / "forward.o"
    with c.open("wb") as out:
        subprocess.run([core / ".lake/build/bin/nativeC", "export", src, "bsf_filter_dump", "vive_bsf_filter_dump",
                        "--trust-foreign-module", src], stdout=out, check=True)
    subprocess.run([cc, "-std=c11", "-fPIC", "-O3", "-I", core / "runtime", "-c", c, "-o", obj], check=True)
    return check.client(build, tmp, replacements=[obj])


def probe(exe, case, trace=False):
    r = subprocess.run([exe, "own-" + case], capture_output=True, timeout=20, check=True,
                       env={**os.environ, **({"VIVE_BSF_TRACE": "1"} if trace else {})})
    events = [(f[1], int(f[2])) for line in r.stderr.decode().splitlines() if (f := line.split()) and f[0] == "VIVE_BSF"]
    return r.stdout.decode().strip(), events


def registered_imports(build):
    symbols = {}
    for unit, expected in (("bsf", ("bsf_chomp", "bsf_prefix", "bsf_prepend", "bsf_movtext_slice", "bsf_textmov_write", "bsf_imx_write")),
                           ("bsf/chomp", ("bsf_filter_chomp",)), ("bsf/dump_extradata", ("bsf_filter_dump",)),
                           ("bsf/imx_dump_header", ("bsf_filter_imx",)),
                           ("bsf/movsub", ("bsf_filter_mov2text", "bsf_filter_text2mov"))):
        nm = subprocess.check_output(["nm", "-u", build / "libavcodec" / (unit + ".o")], text=True)
        names = sorted(word for line in nm.splitlines() if (word := line.split()[-1].lstrip("_")).startswith("vive_"))
        assert names == sorted("vive_" + n for n in expected), (unit, names)
        symbols[unit] = names
    return symbols


def main(a):
    core, production, diagnostic, stock = (p.resolve() for p in (a.core, a.vive_build, a.hooks_build, a.stock_build))
    cc = os.environ.get("CC", "cc")
    with tempfile.TemporaryDirectory() as d:
        tmp = Path(d).resolve()
        for name in ("prod", "hooks", "changed", "san"):
            (tmp / name).mkdir()
        stock_api = check.client(stock, tmp)
        prod = check.client(production, tmp / "prod")
        hooked = check.client(diagnostic, tmp / "hooks")
        instrumentation = check.checked_objects(production, tmp / "san", core / "runtime", cc)
        sanitized = check.client(production, tmp / "san", instrumentation=instrumentation)
        rows = {}
        policies = {"chomp": ("receive", "chomp"), "duplicate": ("receive", "prefix", "forward"),
                    "nonkey": ("receive", "prefix", "forward"), "rewrite": ("receive", "prefix", "allocate", "props", "fill", "unref_input"),
                    "allocate": ("receive", "prefix", "allocate", "unref_input"),
                    "props": ("receive", "prefix", "allocate", "props", "unref_output", "unref_input"),
                    "prefix": ("receive", "prefix", "unref_input"), "chomp-refusal": ("receive", "chomp", "unref_input"),
                    "fill": ("receive", "prefix", "allocate", "props", "fill", "unref_output", "unref_input")}
        for case, expected in policies.items():
            if case in ("prefix", "chomp-refusal", "fill"):
                refusal = {"prefix": "prefix", "chomp-refusal": "chomp", "fill": "prepend"}[case]
                altered = check.client(diagnostic, tmp / "hooks", refuse=refusal)
                public, events = probe(altered, case, trace=True)
                partial = [obj for obj in instrumentation if obj.stem != "bsf_" + refusal]
                sanitized_refusal = check.client(production, tmp / "san", refuse=refusal, instrumentation=partial)
                assert probe(sanitized_refusal, case) == (public, []), case
            else:
                public, events = probe(hooked, case, trace=True)
                assert all(probe(exe, case) == (public, []) for exe in (stock_api, prod, sanitized)), case
            assert tuple(x[0] for x in events) == (*expected, "receive", "receive", "receive"), (case, events)
            assert events[-3][1] < 0 and events[-2][1] < 0 and events[-3][1] == events[-1][1] != events[-2][1]
            rc = int(public.split("rc=")[1].split()[0])
            assert [n for _, n in events[:-3] if n < 0] == ([rc] if rc < 0 else []), (case, events)
            rows[case] = {"public": public, "events": events}
        mutated = changed(core, production, tmp / "changed", cc)
        altered, _ = probe(mutated, "source-forward")
        bulk = check.output(stock_api).decode().splitlines()
        assert all(check.output(exe).decode().splitlines() == bulk for exe in (prod, hooked, sanitized))
        result = {"ffmpeg": REVISION, "compiler_and_runtime": a.revision, "system": platform.system(),
                  "architecture": platform.machine(), "cc": subprocess.check_output([cc, "--version"], text=True).splitlines()[0],
                  "registered": rows, "source_only_forward": {"original": rows["rewrite"]["public"], "changed": altered}, "native_imports": registered_imports(production),
                  "rejections": checker(core / ".lake/build/bin/nativeC", tmp),
                  "stock_production_diagnostic_sanitized": bulk,
                  "file_and_pipe_output_bytes": check.commands(stock / "ffmpeg", production / "ffmpeg", a.reference.resolve(), tmp),
                  "sanitized_custody_cases": len(rows), "nested_registered_callback_and_scope_refusal": True}
        if a.out:
            a.out.write_text(json.dumps(result, indent=2) + "\n")
    print(f"Verified {len(rows)} registered custody paths and {len(result['rejections'])} rejected programs.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock-build", "vive-build", "hooks-build", "core", "reference"):
        p.add_argument("--" + name, type=Path, required=True)
    p.add_argument("--revision", required=True)
    p.add_argument("--out", type=Path)
    main(p.parse_args())
