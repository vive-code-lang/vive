"""Compare a stored file-or-socket decision on the same Linux provider."""
import argparse
import itertools
import json
import os
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
MAX = 2**64 - 1
TAGS = [(0, 0), (17, 23), (MAX, 0), (2**32 + 1, MAX - 1), (MAX, MAX)]


def run(args, **kwargs):
    return subprocess.run(args, check=True, text=True, stdout=subprocess.PIPE, **kwargs).stdout


def check_boundaries(vive, out):
    provider = HERE.parent / "owned-read/protocol.vive"
    choice = HERE / "choice.vive"
    imports = (f'import "{os.path.relpath(provider, out)}" (LateAck)\n'
               f'import "{os.path.relpath(choice, out)}" (Choice, left_choice)\n')
    forwarded = out / "forward.vive"
    forwarded.write_text(imports + """
proc keep in slot:slice<word> late:LateAck@slot ok slot late err slot late
  return ok
end
proc forward in slot:slice<word> late:LateAck@slot ok slot late err slot late
  call keep slot late ?
  return ok
end
""")
    admitted = run([vive, "check", forwarded])
    refused = {
        "stored-anchor": ("scoped record 'LateAck'", """
proc retain in slot:slice<word> late:LateAck@slot stored?:Choice<LateAck,word> ok slot stored err slot late
  call left_choice<LateAck,word> late stored ?
  return ok
end
"""),
        "forge-empty-choice": ("Choice", """
proc forge in left:buffer<word> right:buffer<word> choice?:Choice<word,word> ok choice err left right
  pack choice left right
  return ok
end
"""),
        "discard-choice": ("has no implicit disposer", """
proc abandon in choice:Choice<word,word> ok - err -
  drop choice
  return ok
end
"""),
    }
    diagnostics = {}
    for name, (diagnostic, program) in refused.items():
        source = out / f"{name}.vive"
        source.write_text(imports + program)
        check = subprocess.run([vive, "check", source], capture_output=True, text=True)
        assert check.returncode != 0 and diagnostic in check.stderr, (name, check.stderr)
        diagnostics[name] = check.stderr.strip()
    (out / "boundaries.json").write_text(json.dumps({"forward": admitted.strip(), **diagnostics},
                                                    indent=2) + "\n")


def build_controls(out, cc, cxx, rustc):
    driver, provider = out / "driver.o", out / "provider.o"
    run([cc, "-std=c11", "-O2", "-DCONTROL", "-c", HERE / "host.c", "-o", driver])
    run([cc, "-std=c11", "-O2", "-c", HERE / "provider.c", "-o", provider])
    run([cxx, "-std=c++20", "-O3", HERE / "control.cpp", driver, provider, "-o", out / "cpp"])
    lib = out / "control-rust.a"
    run([rustc, "--edition=2021", "--crate-type=staticlib", "-Copt-level=3", "-Cpanic=abort",
         HERE / "control.rs", "-o", lib])
    run([cc, driver, provider, lib, "-ldl", "-lm", "-pthread", "-o", out / "rust"])


def replay(out, name, control):
    denials = [-1] if control else [-1, 0, 1]
    rows = [(a, b, x, y, d) for a, b in itertools.product(range(2), repeat=2)
            for x, y in TAGS for d in denials]
    lines = "".join(" ".join(map(str, row)) + "\n" for row in rows)
    raw = run([out / name], input=lines)
    layout = list(map(int, run([out / name, "layout"]).split()))
    (out / f"{name}.tsv").write_text("a\tb\tx\ty\tdeny\tok\tresult\tattempts\tfrees\t"
                                     "bytes0\tbytes1\tacquired\tclosed\tclose_order\n" + "".join(
        "\t".join(map(str, (*row, *line.split()))) + "\n"
        for row, line in zip(rows, raw.splitlines(), strict=True)))
    closed = 0
    for (a, b, x, y, deny), line in zip(rows, raw.splitlines(), strict=True):
        ok = deny < 0
        observed = list(map(int, line.split()))
        fds = 1 + a if deny == 0 else 2 + a + b
        want = [int(ok), ((x * 257 + y) & MAX) if ok else MAX]
        if control:
            want.extend([0, 0, 0, 0])
        else:
            want.extend([1 if deny == 0 else 2, 2 if ok else deny,
                         8 * (1 + a), 0 if deny == 0 else 8 * (1 + b)])
        first = list(range(1, 2 + a))
        second = [] if deny == 0 else list(range(2 + a, fds + 1))
        close_order = int("".join(map(str, second + first)))
        want.extend([fds, fds, close_order])
        assert observed == want, ((a, b, x, y, deny), observed, want)
        closed += observed[-2]
    return {"layout": layout, "calls": len(rows), "closed_fds": closed}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("core", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--cc", default="clang-18")
    parser.add_argument("--sanitizer-cc", default="clang-18")
    parser.add_argument("--cxx", default="g++")
    parser.add_argument("--rustc", default="rustc")
    parser.add_argument("--lean", default="lean")
    a = parser.parse_args()
    core, out = a.core.resolve(), a.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    os.environ["VIVE_STDLIB"] = str(core / "std")
    bins = core / ".lake/build/bin"
    src, provider = HERE / "client.vive", HERE / "handles.vive"
    admitted = run([bins / "vive", "check", src])
    check_boundaries(bins / "vive", out)
    generated = run([bins / "nativeC", "export", src, "escape_two", "vive_escape_two",
                     "--trust-foreign-module", provider])
    (out / "generated.c").write_text(generated)
    carrier = re.search(r"typedef struct \{\s*vv_buffer f0;\s*vv_buffer f1;\s*} (vv_type_\d+);",
                        generated).group(1)
    flags = ["-std=c11", "-O2", f"-DCARRIER={carrier}", "-I", core / "runtime", "-I", out]
    object_text = {}
    for mode in ["O3", "Oz"]:
        obj = out / f"choice-{mode}.o"
        run([a.cc, "-std=c11", "-" + mode, "-I", core / "runtime",
             "-c", out / "generated.c", "-o", obj])
        measured = run(["size", obj])
        (out / f"size-{mode}.txt").write_text(measured)
        object_text[mode] = int(measured.splitlines()[1].split()[0])
    for name, cc, extra in [("vive", a.cc, []), ("asan", a.sanitizer_cc,
                              ["-g", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"])]:
        run([cc, *flags, *extra, HERE / "host.c", HERE / "provider.c", "-o", out / name])
    build_controls(out, a.cc, a.cxx, a.rustc)
    proof = run(["lake", "-d", core, "env", a.lean, HERE / "Representation.lean"])
    (out / "proof.txt").write_text(proof)
    results = {name: replay(out, name, name in ("rust", "cpp"))
               for name in ("vive", "asan", "rust", "cpp")}
    result = {"admission": admitted.strip(), "generated_c_bytes": len(generated.encode()),
              "object_text_bytes": object_text,
              "versions": {name: run([name, "--version"]).splitlines()[0]
                           for name in [a.cc, a.cxx, a.rustc, a.lean]}, "products": results}
    (out / "result.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result))


if __name__ == "__main__":
    main()

