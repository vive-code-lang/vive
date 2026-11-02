"""Count marked conversion instructions and profile complete Linux thread handoffs."""
import os

from common import HISTORY, ROOT, history


def boxed(b):
    src = HISTORY / "boxed-slice"
    workers = b.core / "bench/slice-match/query-only/Worker.lean"
    scoped = history("callgrind_instructions", "owned-vector/scoped_ir.py")
    env = {**os.environ, "LEAN_PATH": str(b.core / ".lake/build/lib/lean"), "LD_BIND_NOW": "1"}
    driver = b.out / "boxed-driver.c"
    driver.write_text("""#include <stdbool.h>
#include <stdint.h>
extern bool ENTRY(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);
int main(void) {
    uint64_t actual, expected = 7;
    for (uint64_t i = 4096; i; --i) expected = expected * 33 + 17 + i - 1;
    return !(ENTRY(4096, 1, 17, 0, &actual) && actual == expected);
}
""")
    rows = []
    for item, proc, extra in [("word", "boxed_word_cost", []), ("owner", "boxed_duty_cost", ["--cfg", "owned_duty"])]:
        core = b.export("boxed", src / "trace.vive", proc)
        # Resolve the original library declarations through the checked source
        # graph. Worker numbering may legitimately change between compilers.
        names = [b.run([b.args.lean, "--run", workers, b.entry("boxed", src / "trace.vive"), proc, name], env=env).stdout.strip()
                 for name in ("vector_into_boxed_slice", "boxed_slice_into_vec")]
        code = core.read_text()
        for name in names:
            original = "static inline bool " + name + "("
            if original not in code:
                raise ValueError(f"checked worker {name} is absent in generated code")
            code = code.replace(original, "__attribute__((noinline)) static bool " + name + "(")
        core.write_text(code)
        obj = b.object(core, item + "-core")
        rust = b.out / (item + "-rust.a")
        b.run([b.rust, "--edition=2021", "--crate-type=staticlib", "-Copt-level=3", "-Cpanic=abort",
               "--cfg", "boxed_markers", *extra, src / "cost.rs", "-o", rust])
        for arm, lib, entry, markers in [("vive", obj, "vive_boxed", names),
                                         ("rust", rust, "rust_boxed_work", ["xatu_into_box", "xatu_into_vec"])]:
            main = b.object(driver, arm + "-driver", flags=["-DENTRY=" + entry])
            exe = b.link(item + "-" + arm, [main, lib])
            b.run([exe])
            for operation, worker in zip(("into-box", "into-vec"), markers):
                profile = b.out / (item + "-" + arm + "-" + operation + ".callgrind")
                b.run(["valgrind", "--tool=callgrind", "--quiet", "--collect-atstart=no",
                       "--toggle-collect=" + worker, "--callgrind-out-file=" + str(profile), exe], env=env)
                _, ir, _ = scoped.read(profile)
                if not ir:
                    raise ValueError(f"{worker} did not execute in {arm}'s {item} conversion")
                rows.append(dict(element=item, implementation=arm, operation=operation,
                                 elements=4096, spare=1, worker=worker, instructions=ir))
    return rows


def handoff(b):
    src = HISTORY / "concurrency/typed-wire"
    cost = src / "cost"
    from benchmarks.studies.core.channel_handoff.schedule import COHORTS, measure, reverse_branches
    source = src / "delegate_receiver.vive"
    if b.args.swap_handoff_branches:
        source = reverse_branches(source, b.out / "delegate-swapped.vive")
    unit = b.export("delegate", source, "net", [ROOT / "core/std/owned_channel.vive"])
    core = b.object(unit, "core")
    provider = b.object(b.core / "runtime/owned_channel.c", "provider")
    hand = b.object(cost / "provider_control.c", "hand")
    cpp = b.object(cost / "control.cpp", "cpp", cpp=True)
    rust = b.rust_library(cost / "control.rs", "rust")
    warmups = 12 if b.args.full_handoff else 2
    host = b.object(cost / "host.c", "host", flags=["-DMATCH_PROVIDER", f"-DHANDOFF_WARMUPS={warmups}"])
    exe = b.link("handoff", [host, core, provider, hand, cpp, rust], cpp=True)
    cohorts = COHORTS if b.args.handoff_cohort == "every" else (b.args.handoff_cohort,)
    calls = b.args.handoff_calls or (128 if b.args.full_handoff else 4)
    return measure(b, exe, cost / "bench.py", cohorts=cohorts, full=b.args.full_handoff, calls=calls, warmups=warmups)
