"""Build the fresh-root structural dedup clock subjects in both link orders."""
from argparse import ArgumentParser
from pathlib import Path
import re
import subprocess as sp

HERE = Path(__file__).resolve().parent
HOOKS = "void xatu_dedup_clock_start(void);\nvoid xatu_dedup_clock_stop(void);\n"

def outline_vive(unit, worker, kind):
    symbol = "xatu_unique_" + kind
    unit, uses = re.subn(r"\b" + worker + r"\(", symbol + "(", unit)
    assert uses >= 3
    unit, forms = re.subn(r"static inline (bool|int) " + symbol + r"\(",
                          r"__attribute__((noinline)) \1 " + symbol + "(", unit)
    assert forms == 2
    return unit

def clock_vive(outlined, kind):
    symbol = "xatu_unique_" + kind
    call = rf"(L\d+: )if \(({symbol}\([^)]*\))\) goto (L\d+); goto (L\d+);"
    timed, count = re.subn(call, r"\1xatu_dedup_clock_start(); int timed_ok=\2; "
                           r"xatu_dedup_clock_stop(); if (timed_ok) goto \3; goto \4;", outlined)
    assert count == 1
    return HOOKS + timed

def outline_clang(unit):
    operation = "items.erase(std::unique(items.begin(), items.end()), items.end());"
    before, middle, after = unit.split(operation)
    outlined = before + "xatu_unique_words(items);" + middle + "xatu_unique_owners(items);" + after
    marker = 'extern "C" bool run_dedup_words'
    assert outlined.count(marker) == 1
    bodies = [f'extern "C" __attribute__((noinline)) void xatu_unique_{kind}'
              f'(std::vector<{item}>& items) {{ {operation} }}'
              for kind, item in (("words", "Word"), ("owners", "Key"))]
    return outlined.replace(marker, "\n".join(bodies) + "\n" + marker)

def clock_clang(outlined, kind):
    call = "xatu_unique_" + kind + "(items);"
    assert outlined.count(call) == 1
    return 'extern "C" {\n' + HOOKS + '}\n' + outlined.replace(
        call, "xatu_dedup_clock_start(); " + call + " xatu_dedup_clock_stop();")

def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("library", type=Path, help="core directory with the stdlib under test")
    p.add_argument("issuer", type=Path, help="built core directory containing nativeC and its runtime")
    p.add_argument("out", type=Path, help="new product directory")
    p.add_argument("--kind", choices=("words", "owners"), required=True)
    p.add_argument("--arm", choices=("vive", "clang"), required=True)
    args = p.parse_args()
    library, issuer, out = args.library.resolve(), args.issuer.resolve(), args.out.resolve()
    out.mkdir()
    flags = ["-O3", "-march=x86-64-v3"]
    kernel = "vive_dedup_" + args.kind
    cc, cxx = "clang-18", "clang++-18"
    sp.run([cc, *flags, "-std=c11", "-DKERNEL="+kernel, "-c", HERE/"fresh-clock.c", "-o", out/"clock.o"], check=True)
    if args.arm == "vive":
        root = library/"bench/vector-dedup"/("dedup_"+args.kind+".vive")
        entry = "dedup_"+args.kind+"_run"
        unit = sp.check_output([issuer/".lake/build/bin/nativeC", "export", root, entry, kernel], text=True)
        worker = sp.check_output(["lean", "--run", HERE.parent/"slice-match/query-only/Worker.lean",
                                  root, entry, "vector_dedup"], text=True).strip()
        outlined = outline_vive(unit, worker, args.kind)
        source = out/"timed.c"
        source.write_text(clock_vive(outlined, args.kind))
        link = cc
        options = ["-std=c11", "-I", issuer/"runtime"]
    else:
        outlined = outline_clang((library/"bench/vector-dedup/controls.cpp").read_text())
        source = out/"timed.cpp"
        source.write_text(clock_clang(outlined, args.kind))
        link = cxx
        options = ["-std=c++20", "-stdlib=libstdc++", "-Drun_dedup_words=vive_dedup_words",
                   "-Drun_dedup_owners=vive_dedup_owners"]
    (out/("outlined"+source.suffix)).write_text(outlined)
    sp.run([link, *flags, *options, "-c", source, "-o", out/"timed.o"], check=True)
    for label, objects in [("clock-first", ["clock.o","timed.o"]), ("kernel-first", ["timed.o","clock.o"])]:
        sp.run([link, *(out/o for o in objects), "-pthread", "-ldl", "-lm", "-o", out/label], check=True)

if __name__ == "__main__":
    main()
