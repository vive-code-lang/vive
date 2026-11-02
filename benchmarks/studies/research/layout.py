"""Shared layout traversal, representation widths and index-proof costs."""

import ctypes
from .common import HERE, compile_elf, time_calls
from layout_proofs import prove_layouts
from numeric_domains import Domain
import sharing


def folds(out, args):
    result = {}
    for count in sorted({1, args.layouts}):
        _, sources = sharing.sources(count)
        sources = {name: (text, ".rs" if name.startswith("rust") else ".c") for name, text in sources.items()}
        programs = {}
        for name, (text, extension) in sources.items():
            source = out / (name + f"_{count}" + extension)
            source.write_text(text)
            programs[name] = compile_elf(out, f"{name}_{count}", source)
        for name, flags in (("clang-cpp-shared", []), ("clang-cpp-specialized", ["-DSPECIALIZE"])):
            programs[name] = compile_elf(out, f"{name}_{count}", HERE / "fold.cpp",
                                         extra=[f"-DLAYOUTS={count}", *flags])
        calls = {}
        for name, (path, row) in programs.items():
            fn = ctypes.CDLL(str(path)).fold
            fn.argtypes = [ctypes.c_void_p, ctypes.c_size_t, ctypes.c_uint, ctypes.POINTER(ctypes.c_int64)]
            fn.restype = ctypes.c_int
            row["oracle_cases"] = sharing.validate(fn, count)
            for kind in sorted({0, count // 2, count - 1}):
                values = [(i * 13 + kind * 7) % 199 - 100 for i in range(args.rows)]
                data, length = sharing.buffer(kind, values)
                result_word = ctypes.c_int64()
                def invoke(fn=fn, data=data, length=length, kind=kind, word=result_word):
                    status = fn(data, length, kind, ctypes.byref(word))
                    return status, word.value
                calls[f"{name}/kind-{kind}"] = (invoke, (0, sum(values)))
        result[count] = dict(artifacts={name: row for name, (_, row) in programs.items()},
                             timing=time_calls(calls, 16, args.samples))
    return dict(records=args.rows, batch=16, layout_counts=result)


def proof(out, args):
    layouts, _ = sharing.sources(args.layouts)
    report = prove_layouts(layouts)
    # The solver checks both safety and a counterexample without the alignment
    # premise. Keep the individual SMT queries only when artifacts are requested.
    if args.artifacts:
        for row in report["results"]:
            (out / f"layout-{row['layout']}-{row['obligation']}.smt2").write_text(row["smt2"])
    return {key: report[key] for key in ("solver", "solver_wall_seconds", "layouts", "proved_obligations",
                                         "non_vacuous", "missing_alignment_counterexample",
                                         "signed_sum_overflow_possible")}


def widths(out, args):
    byte = Domain(0, 255)
    i64 = Domain(-(1 << 63), (1 << 63) - 1)
    domains = [
        ("channel", byte, 8),
        ("channel + channel", byte.add(byte), 16),
        ("channel * channel", byte.mul(byte), 16),
        ("four channel products", byte.mul(byte).mul(Domain(4, 4)), 32),
        ("channel - channel", byte.sub(byte), 16),
        ("signed counter", i64, 64),
        ("signed counter product", i64.mul(i64), 128),
        ("beyond primitive widths", Domain(0, 1 << 200), None),
    ]
    rows = []
    for label, d, bits in domains:
        layout = d.layout()
        if layout["storage_bits"] != bits:
            raise ValueError(f"unexpected inferred width for {label}")
        rows.append(dict(expression=label, low=d.low, high=d.high, **layout))
    return dict(domains=rows, numeric_frontend_abi_bits=64)
