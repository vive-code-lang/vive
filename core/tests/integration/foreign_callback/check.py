"""Send checked Vive closures and borrowed payloads through real C providers."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
BIN = CORE / ".lake/build/bin"


def main(work):
    lines = HERE / "lines.vive"
    rounding = HERE / "rounding.vive"
    typed = ["weighted", "distance", "high_bits"]
    for file, roots in [(lines, ["score", "cancel"]), (HERE / "typed.vive", typed), (rounding, ["round_pair"])]:
        request = [BIN / "nativeC", "export-many", "--interface", work / "api.json", file, work]
        for root in roots:
            request += [root, "vive_" + root]
        denied = subprocess.run(request, text=True, capture_output=True)
        assert denied.returncode == 1 and "requires host trust" in denied.stderr, denied.stderr
        subprocess.run([*request, "--trust-foreign-module", file], check=True)

    def exercise(*workers):
        binary = work / "client"
        subprocess.run([os.getenv("CC", "cc"), "-O2", "-std=c11", "-I", CORE / "runtime", "-I", work,
                        HERE / "client.c", *(work / f"vive_{name}.c" for name in typed), *workers, "-lm", "-o", binary], check=True)
        subprocess.run([binary], check=True)

    exercise(work / "vive_score.c", work / "vive_cancel.c", work / "vive_round_pair.c")

    # Use the same C client after the package linker has renamed the callbacks.
    (work / "lines.vive").write_text(lines.read_text())
    (work / rounding.name).write_text(rounding.read_text())
    lens = (HERE / "lens.vive").read_text()
    (work / "lens.vive").write_text(lens)
    (work / "vive.toml").write_text("""[package]
name = "lines"
version = "1"
sources = ["lens.vive", "rounding.vive"]
[[module]]
name = "lines"
surface = ["lines.vive"]
[exports]
round_pair = "vive_round_pair"
at = "vive_at"
accumulate = "vive_accumulate"
"lines.score" = "vive_score"
"lines.cancel" = "vive_cancel"
[native]
trust = ["lines@1/lines.vive", "lines@1/lens.vive", "lines@1/rounding.vive"]
inline = ["vive_at", "vive_accumulate"]
""")
    archive = work / "lines.a"
    subprocess.run([sys.executable, "-S", CORE.parent / "vive", "package", "build", work,
                    "--cache", work / "cache", "--kind", "static", "--header", work / "lines.h", "-o", archive],
                   stdout=subprocess.DEVNULL, check=True)
    exercise(archive)
    for compiler, standard, client in [(os.getenv("CXX", "c++"), "c++20", "lens.cc"),
                                       (os.getenv("CC", "cc"), "c11", "edits.c")]:
        binary = work / "client"
        subprocess.run([compiler, "-O2", "-std=" + standard, "-I", CORE / "runtime",
                        "-I", work, HERE / client, archive, "-o", binary], check=True)
        subprocess.run([binary], check=True)

    def reject(source, reason):
        path = work / "bad.vive"
        path.write_text(source)
        bad = subprocess.run([BIN / "vive", "check", path], capture_output=True, text=True)
        assert bad.returncode == 1 and reason in bad.stderr, bad.stderr

    for old, new, reason in [
        ("c noescape", "c", "requires a noescape provider"),
        ("Visitor.line<C>", "Visitor.line<word>", "must match"),
        ("line(edit self", "line(take self", "retain its context"),
        ("weight:word", "weight:bytes@part", "remain live on both exits"),
    ]:
        reject(lines.read_text().replace(old, new), reason)
    reject("extern c noescape ambient orphan(n:word) = visit", "must bind a scoped callback")
    # Even a strict operation behind a 'false' guard in the selected method
    # requires default controls. Check the source before eliminating branches.
    reject(rounding.read_text().replace("with ambient", "if stop ^ stop"),
           "requires independent floating-point controls")
    reject(lens.replace("via read_lens", "via escape") + """
private fn escape(q:ref<Offset>, view:ref<Lens>) -> xs:slice<word>@view
  return view.data()?
""", "remain live on both exits")
    print("Scoped callback, repeated edits, refusal, fault and borrowed typed C payloads passed")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        main(Path(tmp).resolve())
