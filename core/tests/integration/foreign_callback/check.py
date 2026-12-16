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
    loans = HERE / "loans.vive"
    typed = ["weighted", "distance", "high_bits"]
    for file, roots in [(lines, ["score", "cancel"]), (HERE / "typed.vive", typed),
                        (rounding, ["round_pair", "drop_fields"]), (loans, ["score_weights"])]:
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

    exercise(work / "vive_score.c", work / "vive_cancel.c", work / "vive_round_pair.c",
             work / "vive_drop_fields.c", work / "vive_score_weights.c")

    # Package the captures as a named group and run the same client after callback relocation.
    library = work / "weights"
    library.mkdir()
    captured = loans.read_text()
    grouped = captured.replace("walk_weights(weights:bytes, edit dst:mutbytes,", "walk_weights(..ctx:Weights,")
    grouped = grouped.replace("via add_weight(weights, dst)", "via add_weight(ctx.weights, ctx.dst)")
    (library / loans.name).write_text("signature Weights(weights:bytes, edit dst:mutbytes)\n" + grouped)
    (library / "vive.toml").write_text("""[package]
language = "1"
name = "weights"
version = "1"
sources = ["loans.vive"]
[native]
trust = ["weights@1/loans.vive"]
""")
    package = [sys.executable, "-S", CORE.parent / "vive", "package"]
    subprocess.run([*package, "pack", library, "-o", work / "weights.vpkg"], check=True, stdout=subprocess.DEVNULL)
    for source in [lines, rounding]:
        (work / source.name).write_text(source.read_text())
    lens = (HERE / "lens.vive").read_text()
    (work / "lens.vive").write_text("pub import weights (score_weights)\n" + lens)
    (work / "vive.toml").write_text("""[package]
language = "1"
name = "lines"
version = "1"
sources = ["lens.vive", "rounding.vive", "lines.vive"]
[dependencies]
weights = { artifact = "weights.vpkg" }
[exports]
round_pair = "vive_round_pair"
drop_fields = "vive_drop_fields"
score_weights = "vive_score_weights"
at = "vive_at"
accumulate = "vive_accumulate"
score = "vive_score"
cancel = "vive_cancel"
[native]
trust = ["lines@1/lines.vive", "lines@1/lens.vive", "lines@1/rounding.vive", "weights@1/loans.vive"]
inline = ["vive_at", "vive_accumulate"]
""")
    archive = work / "lines.a"
    subprocess.run([*package, "build", work,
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
    reject(captured.replace("via add_weight(weights, dst)", "via add_weight(dst, weights)"),
           "must name an initial parameter prefix")
    reject(captured.replace("walk_weights(weights:bytes, edit dst", "walk_weights(weights:bytes, dst")
                   .replace("walk_weights(weights, edit dst", "walk_weights(weights, dst"),
           "callback loan dst requires edit access")
    # The concrete driver reaches the bank write through a generic method call.
    reject("""
record Cell key:word derive copy forget
interface Touch
  fn step(edit s:Self, edit dst:mutbytes)

fn remember(edit s:Cell, edit dst:mutbytes)
  save dst 71

impl Touch for Cell
  step = remember

fn apply<C>(edit s:C, edit dst:mutbytes)
  Touch.step(edit s, edit dst)?

extern c noescape fn drive(edit s:Cell, edit dst:mutbytes) = apply_cell via apply(s, dst)

""", "must preserve its captured loan descriptor at argument 2")
    reject("extern c noescape ambient fn orphan(n:word) = visit", "must bind a scoped callback")
    effect = """
opaque mobile record Hold dispose clobbers_fp c settle value:word
fn consume<T>(take obj:T)
  drop obj
"""
    for value in ("Hold(stop)", "[Hold(stop)]"):
        reject(effect + rounding.read_text().replace("  with ambient", f"  consume({value})?\n  with ambient"),
               "releases storage that may change floating-point controls")
    # Even a strict operation behind a 'false' guard in the selected method
    # requires default controls. Check the source before eliminating branches.
    reject(rounding.read_text().replace("with ambient", "if (stop ^ stop) != 0"),
           "requires independent floating-point controls")
    reject(lens.replace("via read_lens", "via escape") + """
fn escape(q:&Offset, view:&Lens) -> xs:word[]@view
  return view.data()?
""", "remain live on both exits")
    print("Scoped callback, repeated edits, refusal, fault and borrowed typed C payloads passed")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        main(Path(tmp).resolve())
