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
    typed = ["weighted", "distance", "high_bits"]
    for file, roots in [(lines, ["score", "cancel"]), (HERE / "typed.vive", typed)]:
        request = [BIN / "nativeC", "export-many", "--interface", work / "api.json", file, work]
        for root in roots:
            request += [root, "vive_" + root]
        denied = subprocess.run(request, text=True, capture_output=True)
        assert denied.returncode == 1 and "requires host trust" in denied.stderr, denied.stderr
        subprocess.run([*request, "--trust-foreign-module", file], check=True)

    def exercise(*workers):
        binary = work / "client"
        subprocess.run([os.getenv("CC", "cc"), "-O2", "-std=c11", "-I", CORE / "runtime", "-I", work,
                        HERE / "client.c", *(work / f"vive_{name}.c" for name in typed), *workers, "-o", binary], check=True)
        subprocess.run([binary], check=True)

    exercise(work / "vive_score.c", work / "vive_cancel.c")

    # Use the same C client after the package linker has renamed the callbacks.
    (work / "lines.vive").write_text(lines.read_text())
    lens = (HERE / "lens.vive").read_text()
    (work / "lens.vive").write_text(lens)
    (work / "vive.toml").write_text("""[package]
name = "lines"
version = "1"
sources = ["lens.vive"]
[[module]]
name = "lines"
surface = ["lines.vive"]
[exports]
at = "vive_at"
accumulate = "vive_accumulate"
"lines.score" = "vive_score"
"lines.cancel" = "vive_cancel"
[native]
trust = ["lines@1/lines.vive", "lines@1/lens.vive"]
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

    path = work / "bad.vive"
    for old, new, reason in [
        ("c noescape", "c", "requires a noescape provider"),
        ("Visitor.line<C>", "Visitor.line<word>", "must match"),
        ("line(edit self", "line(take self", "retain its context"),
        ("weight:word", "weight:bytes@part", "remain live on both exits"),
    ]:
        path.write_text(lines.read_text().replace(old,new))
        bad = subprocess.run([BIN / "vive", "check", path], capture_output=True, text=True)
        assert bad.returncode == 1 and reason in bad.stderr, bad.stderr
    path.write_text(lens.replace("via read_lens", "via escape") + """
private fn escape(q:ref<Offset>, view:ref<Lens>) -> xs:slice<word>@view
  return view.data()?
""")
    bad = subprocess.run([BIN / "vive", "check", path], capture_output=True, text=True)
    assert bad.returncode == 1 and "remain live on both exits" in bad.stderr, bad.stderr
    print("Scoped callback, repeated edits, refusal, fault and borrowed typed C payloads passed")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        main(Path(tmp).resolve())
