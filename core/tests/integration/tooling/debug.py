"""Resolve a breakpoint and inline stack through two imports and an export."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]


def run(*args, **kwargs):
    p = subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, **kwargs)
    if p.returncode:
        raise RuntimeError(f"{args} exited {p.returncode}\n{p.stdout}")
    return p.stdout


def breakpoints(image, filename, lines, live=False):
    if shutil.which("lldb"):
        commands = [f"breakpoint set -f {filename} -l {line} --move-to-nearest-code false"
                    for line in lines] + ["breakpoint list -v"]
        if live:
            commands += ["settings set target.disable-aslr false", "run", "bt", "continue"]
        flags = [arg for cmd in commands for arg in ("-o", cmd)]
        return run("lldb", "--no-lldbinit", "--batch", *flags, image)

    # GDB lists the breakpoint address but omits the inline chain when no
    # inferior is running. Resolve those linked addresses with binutils.
    commands = [f"break {filename}:{line}" for line in lines] + ["info breakpoints"]
    if live:
        commands += ["set disable-randomization off", "run", "bt", "continue"]
    flags = [arg for cmd in commands for arg in ("-ex", cmd)]
    trace = run("gdb", "-nx", "--batch", *flags, image)
    addresses = re.findall(r"(?m)^\s*\d+(?:\.\d+)?\s+.*?(0x[\da-fA-F]+)", trace)
    assert addresses, trace
    return trace + run("addr2line", "-ifp", "-e", image, *addresses)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--run", action="store_true", help="also stop a live process in the debugger")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        driver = work / "driver.c"
        driver.write_text('''#include <stdbool.h>
#include <stdint.h>
extern bool vive_calc(uint64_t, uint64_t *);
int main(void) {
    uint64_t result;
    return vive_calc(UINT64_MAX, &result) && result == 6 ? 0 : 1;
}
''')
        source = work / "generated.c"

        def build(name, mode, *flags, file="entry.vive"):
            exe = work / name
            source.write_text(run(CORE / ".lake/build/bin/nativeC", "export",
                                  HERE / file, "compute", "vive_calc", mode))
            run("clang", "-std=c11", "-g", "-fno-omit-frame-pointer", "-fno-optimize-sibling-calls",
                *flags, "-I", CORE / "runtime", source, driver, "-o", exe)
            return exe

        for mode, level in [("--debug", "-O0"), ("--debug-info", "-O2")]:
            exe = build(level[1:], mode, level)
            run(exe)
            trace = breakpoints(exe, "arithmetic.vive", [4], args.run)
            print(trace.strip())
            assert "increment" in trace and "arithmetic.vive:4" in trace, trace
            if args.run:
                assert "calculate" in trace and "compute" in trace, trace
                assert "middle.vive:4" in trace and "entry.vive:4" in trace, trace
            if level == "-O2":
                assert "inlined" in trace, trace

        # Bind a value entry and a physical entry from outside their source directory.
        for file, entry in [("middle.vive", "calculate"), ("entry.vive", "compute")]:
            exe = work / entry
            run(CORE.parent / "vive", "build", HERE / file, "--entry", entry, "--inputs",
                str(2**64 - 1), "--debug", "-o", exe, cwd=work, env={**os.environ, "CC": "clang"})
            assert json.loads(run(exe))["rows"][0]["word"] == 6
            trace = breakpoints(exe, "arithmetic.vive", [4], args.run)
            assert "increment" in trace and f"{HERE / 'arithmetic.vive'}:4" in trace, trace
            if args.run:
                assert "calculate" in trace and "middle.vive:4" in trace, trace

        # A scalar tabulation overwrites its index and has no second slot to name.
        table = CORE / "spec/examples/storage-table-arithmetic.vive"
        source.write_text(run(CORE / ".lake/build/bin/nativeC", table, "--debug-info"))
        exe = work / "table"
        run("clang", "-std=c11", "-O2", "-g", "-I", CORE / "runtime", source, "-o", exe)
        assert run(exe).strip() == "44"

        # A fused multiply or branch would erase one of these breakpoints.
        exe = build("choose", "--debug", "-O0", file="decide.vive")
        run(exe)
        trace = breakpoints(exe, "decide.vive", [4, 7])
        assert "decide.vive:4" in trace and "decide.vive:7" in trace, trace

        # Unsigned wrap is defined by +%. Instrument it deliberately to observe
        # the sanitizer's file and line without introducing undefined behavior.
        exe = build("checked", "--debug-info", "-O1", "-fsanitize=unsigned-integer-overflow")
        report = run(exe, env={**os.environ, "UBSAN_OPTIONS": "halt_on_error=0"})
        assert "arithmetic.vive:4:" in report and "unsigned integer overflow" in report, report
        print(report.strip())


if __name__ == "__main__":
    main()
