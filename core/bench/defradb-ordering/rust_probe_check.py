"""Exercise the experimental Rust renderer's loops, bounds exits and admission."""
from pathlib import Path
import subprocess
import tempfile

CORE = Path(__file__).resolve().parents[2]
RENDERER = CORE / "bench/defradb-ordering/RustProbe.lean"

SOURCE = """proc nested in data:owner count:word result i j ok data:owner count:word result:word err data:owner count:word result:word
  set result 0
  set i 0
  set j 0
outer:
  lt i count -> begin done
begin:
  set j 0
inner:
  lt j count -> read next
read:
  load result data j else invalid
  add result result i
  add j j 1
  jump inner
next:
  add i i 1
  jump outer
done:
  clear i
  clear j
  return ok
invalid:
  clear i
  clear j
  return err
end
"""


def render(source):
    return subprocess.run(["lake", "env", "lean", "--run", str(RENDERER),
                           str(source), "nested"], cwd=CORE, text=True,
                          capture_output=True)


def main():
    with tempfile.TemporaryDirectory(prefix="vive-rust-probe-") as tmp:
        root = Path(tmp)
        source = root / "nested.vive"
        source.write_text(SOURCE)
        result = render(source)
        if result.returncode:
            raise RuntimeError(result.stdout + result.stderr)
        (root / "nested.rs").write_text(result.stdout)
        source.write_text("""proc nested in result ok result:word err result:word
  set result 0
spin:
  jump spin
end
""")
        divergent = render(source)
        if divergent.returncode:
            raise RuntimeError(divergent.stdout + divergent.stderr)
        (root / "divergent.rs").write_text(divergent.stdout)
        (root / "main.rs").write_text('''include!("nested.rs");
mod divergent { include!("divergent.rs"); }
fn main() {
    let _: fn() -> (bool, u64) = divergent::vive_leaf;
    assert_eq!(vive_leaf(&[], 0), (true, 0, 0));
    assert_eq!(vive_leaf(&[7, 11], 2), (true, 2, 12));
    assert_eq!(vive_leaf(&[u64::MAX, u64::MAX], 2), (true, 2, 0));
    assert_eq!(vive_leaf(&[7], 2), (false, 2, 7));
    assert_eq!(vive_leaf(&[], 1), (false, 1, 0));
}
''')
        subprocess.run(["rustc", "--edition=2021", "-Awarnings", "-Copt-level=3",
                        str(root / "main.rs"), "-o", str(root / "run")], check=True)
        subprocess.run([str(root / "run")], check=True)
        # A valid Core owner mutation must fail the read-only target admission.
        source.write_text(SOURCE.replace("  load result data j else invalid",
                                         "  store data j result else invalid"))
        mutation = render(source)
        assert mutation.returncode != 0
        assert "read-only loads" in mutation.stderr, mutation.stdout + mutation.stderr
    print("Rust probe: nested loops, empty/truncated slices, wrapping arithmetic, divergent compilation and mutation rejection passed")


if __name__ == "__main__":
    main()
