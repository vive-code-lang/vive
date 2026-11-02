"""Checked arithmetic size, speed, link policy and exported reachability."""

import json
from pathlib import Path
import subprocess
import time

from .common import HERE, ROOT, artifact, compile_elf, must_trap, time_calls, word_function
from compiler import build, compile_source, emit
from size_optimization import rust_source

PROTOTYPE = ROOT / "examples/prototype/kernel.vive"
DOMAINS = ROOT / "examples/domains"


def expected(n):
    return 0 if n < 0 else n * (n - 1) * (2 * n - 1) // 6


def build_vive(out, source, target, profile, name, **options):
    path = out / (name + (".wasm" if target == "wasm" else ".so"))
    started = time.perf_counter()
    result = build(source, target, profile, path, **options)
    row = artifact(path, time.perf_counter() - started)
    row["command"] = result["command"]
    row["backend_attempts"] = [{key: trial[key] for key in ("optimization", "bytes", "seconds")}
                               for trial in result["backend_attempts"]]
    return path, row, result["command"]


def native(out, args):
    generated = out / "kernel.c"
    generated.write_text(emit(compile_source(PROTOTYPE.read_text())))
    rust = {}
    for policy in ("direct", "unwrap"):
        rust[policy] = out / (policy + ".rs")
        rust[policy].write_text(rust_source(policy == "direct"))
    programs = {}
    for name, opt, source, options in [
        ("portable-mul-system-link", "z", generated, dict(tuned=False, extra=["-D__wasm__"])),
        ("builtin-mul-system-link", "z", generated, dict(tuned=False)),
        ("builtin-mul-lld", "z", generated, {}),
        ("omit-unwind", "z", generated, dict(unwind=False)),
        ("rust-direct-omit-unwind", "3", rust["direct"], dict(unwind=False)),
    ]:
        programs[name] = compile_elf(out, name, source, opt, **options)
    for opt in ("z", "s", "3"):
        for name, source in [("clang-cpp", HERE / "baseline.cpp"), ("rust-direct", rust["direct"]),
                             ("rust-unwrap", rust["unwrap"])]:
            label = f"{name}-O{opt}"
            programs[label] = compile_elf(out, label, source, opt)
    for profile in ("dev", "speed", "size"):
        path, row, command = build_vive(out, PROTOTYPE, "native", profile, "vive-" + profile)
        programs["vive-" + profile] = (path, row)
    stripped_path, selected, _ = build_vive(out, PROTOTYPE, "native", "size", "kernel-root", exports=["kernel"])
    if selected["exports"] != ["bl_fn_kernel"] or word_function(stripped_path, "kernel")(97) != expected(97):
        raise ValueError("unselected square root remained exported")
    # The size profile's chosen command retains its actual optimization level.
    unstripped = out / "vive-size-unstripped.so"
    unstripped_command = [arg for arg in command if arg != "-Wl,--strip-all"]
    unstripped_command[-1] = str(unstripped)
    started = time.perf_counter()
    subprocess.run(unstripped_command, check=True)
    programs["vive-size-unstripped"] = (unstripped, artifact(unstripped, time.perf_counter() - started))
    calls = {}
    for name, (path, _) in programs.items():
        kernel = word_function(path, "kernel")
        for n in (-9223372036854775808, -1, 0, 1, 97, 10000):
            if kernel(n) != expected(n):
                raise ValueError(f"bad checked sum for {name}({n})")
        square = word_function(path, "square")
        if square(-3037000499) != 3037000499 ** 2:
            raise ValueError(f"bad square boundary for {name}")
        must_trap(square, 3037000500)
        calls[name] = (lambda fn=kernel: fn(args.rows), expected(args.rows))
    timing = time_calls(calls, 32, args.samples)
    return dict(input=args.rows, batch=32, artifacts={name: row for name, (_, row) in programs.items()},
                selected_export=selected, timing=timing)


def wasm_cases(out, paths):
    data = out / "wasm-fixtures.json"
    data.write_text(json.dumps(paths))
    subprocess.run(["node", str(HERE / "wasm-check.mjs"), str(data)], check=True)


def wasm(out, args):
    programs, fixtures = {}, []
    checks = [("kernel", [n], expected(n)) for n in (-1, 0, 10, 97, 10000)]
    checks += [("square", [-3037000499], 3037000499 ** 2), ("square", [3037000500], None)]
    for profile in ("dev", "size", "speed"):
        path, row, command = build_vive(out, PROTOTYPE, "wasm", profile, "vive-" + profile)
        programs["vive-" + profile] = row
        fixtures.append(fixture(path, checks))
        cpp = out / ("clang-cpp-" + profile + ".wasm")
        cpp_cmd = ["clang++" if i == 0 else "-std=c++17" if arg == "-std=gnu11" else arg
                   for i, arg in enumerate(command)]
        cpp_cmd[-3:] = [str(HERE / "baseline.cpp"), "-o", str(cpp)]
        started = time.perf_counter()
        subprocess.run(cpp_cmd, check=True)
        programs["clang-cpp-" + profile] = artifact(cpp, time.perf_counter() - started)
        fixtures.append(fixture(cpp, checks))
    # Rust's Wasm target is independently installable. When available, measure
    # the same checked no_std implementation with Wasm's native trap.
    libdir = Path(subprocess.check_output(["rustc", "--target=wasm32-unknown-unknown",
                                           "--print=target-libdir"], text=True).strip())
    if libdir.is_dir() and any(libdir.glob("libcore-*.rlib")):
        source = out / "direct.rs"
        source.write_text(rust_source(True).replace('unsafe {core::arch::asm!("ud2",options(noreturn));}',
                                                    'core::arch::wasm32::unreachable()'))
        path = out / "rust-direct-size.wasm"
        started = time.perf_counter()
        subprocess.run(["rustc", "--edition=2021", "--target=wasm32-unknown-unknown", "--crate-type=cdylib",
                        "-C", "opt-level=z", "-C", "strip=symbols", "-C", "panic=abort", str(source),
                        "-o", str(path)], check=True)
        programs["rust-direct-size"] = artifact(path, time.perf_counter() - started)
        fixtures.append(fixture(path, checks))
        rust_status = "measured"
    else:
        rust_status = "wasm32-unknown-unknown Rust target unavailable"
    wasm_cases(out, fixtures)
    return dict(artifacts=programs, rust_wasm=rust_status)


def fixture(path, cases):
    # JSON numbers cannot transport the full i64 boundary to JS.
    return dict(path=str(path), cases=[dict(entry=entry, args=[str(v) for v in values],
                                           expected=None if expected is None else str(expected))
                                      for entry, values, expected in cases])


def domain_artifacts(out, args):
    programs, fixtures = {}, []
    inputs = {
        "kernel": [("kernel", [97], expected(97)), ("kernel", [10001], None)],
        "channel": [("kernel", [254], 255), ("kernel", [255], 255), ("kernel", [256], None)],
        "counter": [("merge", [9223372036854775807, 1], -9223372036854775808),
                    ("merge", [-9223372036854775808, -1], 9223372036854775807)],
    }
    for name, cases in inputs.items():
        source = DOMAINS / (name + ".vive")
        for profile in ("size", "speed"):
            for target in ("native", "wasm"):
                label = f"{name}-{profile}-{target}"
                path, programs[label], _ = build_vive(out, source, target, profile, label)
                if target == "wasm":
                    fixtures.append(fixture(path, cases))
                else:
                    for entry, values, answer in cases:
                        fn = word_function(path, entry, len(values))
                        if answer is None:
                            must_trap(fn, *values)
                        elif fn(*values) != answer:
                            raise ValueError(f"wrong domain result: {label} {entry}{values}")
    wasm_cases(out, fixtures)
    return dict(abi_word_bits=64, artifacts=programs)
