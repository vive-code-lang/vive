"""Exercise loops, bounds exits and admission through a Rust borrowing interface."""
from pathlib import Path
import subprocess
import tempfile

CORE = Path(__file__).resolve().parents[2]
RENDERER = CORE / "tools/rust_host.py"

SOURCE = """pub proc nested in data:owner val count:word result?:word ok = result err = result
  locals i:word j:word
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
  owner.load result data j else invalid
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
    return subprocess.run([str(RENDERER), "export",
                           str(source), "nested"], cwd=CORE, text=True,
                          capture_output=True)


def main():
    with tempfile.TemporaryDirectory(prefix="vive-rust-export-") as tmp:
        root = Path(tmp)
        source = root / "nested.vive"
        source.write_text(SOURCE)
        result = render(source)
        if result.returncode:
            raise RuntimeError(result.stdout + result.stderr)
        (root / "nested.rs").write_text(result.stdout)
        source.write_text("""pub proc nested in result ok result:word err result:word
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
    let _: fn() -> Result<u64, u64> = divergent::evaluate;
    assert_eq!(evaluate(&[], 0), Ok(0));
    assert_eq!(evaluate(&[7, 11], 2), Ok(12));
    assert_eq!(evaluate(&[u64::MAX, u64::MAX], 2), Ok(0));
    assert_eq!(evaluate(&[7], 2), Err(7));
    assert_eq!(evaluate(&[], 1), Err(0));
}
''')
        subprocess.run([CORE / "tools/rust_host.py", "rustc", "--edition=2021", "-Awarnings", "-Copt-level=3",
                        str(root / "main.rs"), "-o", str(root / "run")], check=True)
        subprocess.run([str(root / "run")], check=True)
        # A valid Core owner mutation must fail the read-only target admission.
        source.write_text(SOURCE.replace("  owner.load result data j else invalid",
                                         "  owner.store data j result else invalid"))
        mutation = render(source)
        assert mutation.returncode != 0
        assert "shared word slice" in mutation.stderr, mutation.stdout + mutation.stderr
    print("Rust bindings exercised nested loops, empty/truncated slices, wrapping arithmetic, divergent compilation and mutation rejection passed")


if __name__ == "__main__":
    main()
