"""Source-form and worker-protocol footprint experiments."""

import ctypes
from itertools import product
import json
import os
import platform
import runpy
import shutil
import subprocess
import sys

from .common import HERE, ROOT
from .reference import older_core
from artifacts import inspect_elf
from benchmarks.build import lake_for
from benchmarks.studies.core.optimizer.probe import text_bytes


def word_or(out, args):
    import tiktoken

    core = args.core.resolve()
    cc = os.environ.get("CC", "clang")
    sources = HERE / "word-or"
    rows = {}
    for name in ("union", "expanded", "clang-cpp", "rust"):
        obj = out / (name + ".o")
        row = {}
        if name in ("union", "expanded"):
            path = sources / (name + ".vive")
            procedure = path.read_text()
            row["tokens"] = {n: len(tiktoken.get_encoding(n).encode(procedure))
                             for n in ("o200k_base", "cl100k_base")}
            if older_core(core):
                path = out / (name + ".vive")
                path.write_text("import storage\n" + procedure)
            c = out / (name + ".c")
            c.write_bytes(subprocess.check_output([core / ".lake/build/bin/nativeC", "export", path,
                                                   "channelmap_mask", "vive_mask"]))
            subprocess.run([cc, "-O3", "-fPIC", "-std=c11", "-I", core / "runtime", "-c", c, "-o", obj],
                           check=True)
        elif name == "clang-cpp":
            subprocess.run(["clang++", "-O3", "-fPIC", "-std=c++17", "-c", sources / "baseline.cpp",
                            "-o", obj], check=True)
        else:
            subprocess.run(["rustc", "--edition=2021", "--crate-type=lib", "--emit=obj", "-C", "opt-level=3",
                            "-C", "panic=abort", sources / "baseline.rs", "-o", obj], check=True)
        row["object_text_bytes"] = text_bytes(obj)
        lib = out / (name + ".so")
        subprocess.run([cc, "-shared", obj, "-o", lib], check=True)
        fn = ctypes.CDLL(str(lib)).vive_mask
        word = ctypes.c_uint64
        fn.argtypes, fn.restype = [word, word, ctypes.POINTER(word)], ctypes.c_bool
        # Distinguish overlapping/disjoint bits and FFmpeg's unknown-channel result.
        for previous, channel in product((0, 1, 0x81, 0x123456789abcdef0, 2**64 - 1),
                                         (0, 1, 7, 31, 62, 63, 64, 2**64 - 1)):
            result = word()
            expected = previous | (1 << channel) if channel < 63 else 2**64 - 1
            if not fn(previous, channel, ctypes.byref(result)) or result.value != expected:
                raise ValueError(f"incorrect channel mask for {name}({previous}, {channel})")
        rows[name] = row
    return dict(cases_per_implementation=40, arms=rows)


def fork_protocol(out, args):
    core = args.core.resolve()
    source = ROOT / "core/design/protocol-obligations/fork"
    targets = runpy.run_path(str(source / "check_plan.py"))["target_table"]
    if args.fork_units:
        provenance = json.loads((args.fork_units / "report.json").read_text())["result"]["generator_revision"]
    else:
        lake = lake_for(core, args.lake)
        # The internal fork planner imports two compiler modules outside nativeC.
        subprocess.run([lake, "build", "Vive.Compiler.Scheduler", "Vive.Compiler.RowAdapter"],
                       cwd=core, stdout=sys.stderr, check=True)
        probe = [lake, "env", "lean", "--run", source / "JoinPlan.lean"]
        provenance = subprocess.check_output(["git", "-C", core, "rev-parse", "HEAD"], text=True).strip()
    elf = (platform.system(), platform.machine()) == ("Linux", "x86_64")
    rows = []
    workers = [("work", "settled")] if args.check_only else [("work", "work"), ("work", "settled")]
    cc = os.environ.get("CC", "clang")
    for left, right in workers:
        observations = {}
        for mode in ("selected", "full-table"):
            options = [] if mode == "selected" else ["table"]
            c = out / f"{left}-{right}-{mode}.c"
            if args.fork_units:
                shutil.copyfile(args.fork_units / c.name, c)
            else:
                c.write_bytes(subprocess.check_output([*probe, *options, source / "owners.vive", "main",
                                                       left, right, *targets((left, right))], cwd=core))
            if args.emit_only:
                continue
            optimizations = (["-O3"] if args.check_only else ["-O3", "-Os"]) if elf else []
            for opt in optimizations:
                obj = out / (c.stem + opt + ".o")
                subprocess.run([cc, opt, "-march=x86-64-v3", "-std=c11", "-ffunction-sections",
                                "-fdata-sections", "-I", core / "runtime", "-c", c, "-o", obj], check=True)
                sections = {s["name"]: s["bytes"] for s in inspect_elf(obj)["sections"]}
                rows.append(dict(left=left, right=right, lowering=mode, optimization=opt,
                                 entry_text_bytes=sections[".text.vive_checked_join"],
                                 entry_rodata_bytes=sum(n for s, n in sections.items()
                                                        if s.startswith(".rodata.vive_checked_join")),
                                 unit_text_rodata_bytes=sum(n for s, n in sections.items()
                                                           if s.startswith((".text", ".rodata")))))
            exe = out / (c.stem + "-check")
            subprocess.run([cc, "-O2", "-std=c11", "-pthread", "-DVIVE_OBSERVE=1", "-DSTATUS_ONLY=0",
                            f"-DLEFT_CAN_RETAIN={int(left == 'work')}", f"-DRIGHT_CAN_RETAIN={int(right == 'work')}",
                            "-I", core / "runtime", c, source / "driver.c", source / "status.c",
                            core / "runtime/runtime.c", "-o", exe], check=True)
            histories = [json.loads(line) for line in subprocess.check_output([exe], text=True).splitlines()]
            for result, (l, r) in zip(histories, product(range(2), repeat=2), strict=True):
                held = 2 * (left == "work") * l + (right == "work") * r
                if result["status"] != ("ok" if held == 3 else "err") or result["rows"][1]["saved"] != [40 + held]:
                    raise ValueError("worker ownership or continuation differed")
            observations[mode] = histories
        if not args.emit_only and observations["selected"] != observations["full-table"]:
            raise ValueError("selected worker lowering changed a fork result")
    target = "portable generated C" if args.emit_only else ("x86-64-v3" if elf else "host correctness smoke")
    return dict(generator_revision=provenance, target=target, cases_per_plan=0 if args.emit_only else 4, artifacts=rows)
