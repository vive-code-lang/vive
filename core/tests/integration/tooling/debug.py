"""Resolve a breakpoint and inline stack through two imports and an export."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]


def run(*args, **kwargs):
    p = subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, **kwargs)
    if p.returncode:
        raise RuntimeError(f"{args} exited {p.returncode}\n{p.stdout}")
    return p.stdout


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--run", action="store_true", help="also stop a live process in LLDB")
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
            commands = ["breakpoint set --file arithmetic.vive --line 4"]
            if args.run:
                commands += ["settings set target.disable-aslr false", "run", "bt", "continue"]
            flags = [arg for command in commands for arg in ("-o", command)]
            trace = run("lldb", "--no-lldbinit", "--batch", *flags, exe)
            print(trace.strip())
            assert "increment" in trace and "arithmetic.vive:4" in trace, trace
            if args.run:
                assert "calculate" in trace and "compute" in trace, trace
                assert "middle.vive:4" in trace and "entry.vive:4" in trace, trace
            if level == "-O2":
                assert "inlined" in trace, trace

        # A fused multiply or branch would erase one of these breakpoints.
        exe = build("choose", "--debug", "-O0", file="decide.vive")
        run(exe)
        trace = run("lldb", "--no-lldbinit", "--batch",
                    "-o", "breakpoint set -f decide.vive -l 4 --move-to-nearest-code false",
                    "-o", "breakpoint set -f decide.vive -l 7 --move-to-nearest-code false",
                    "-o", "breakpoint list -v", exe)
        assert "decide.vive:4" in trace and "decide.vive:7" in trace, trace

        # Unsigned wrap is defined by +%. Instrument it deliberately to observe
        # the sanitizer's file and line without introducing undefined behavior.
        exe = build("checked", "--debug-info", "-O1", "-fsanitize=unsigned-integer-overflow")
        report = run(exe, env={**os.environ, "UBSAN_OPTIONS": "halt_on_error=0"})
        assert "arithmetic.vive:4:" in report and "unsigned integer overflow" in report, report
        print(report.strip())


if __name__ == "__main__":
    main()
