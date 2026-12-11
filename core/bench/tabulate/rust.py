"""Run literal table hits, refusals and recovery through the checked Rust target."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from literals import CORE, MAX, wrapper

with TemporaryDirectory() as temp:
    build = Path(temp)
    rust = CORE / "tools/rust_host.py"
    roots, cases = {}, []
    for bits in (8, 16, 32, 64):
        source = build / f"values{bits}.vive"
        high = (1 << bits) - 1
        source.write_text(f"private table values u{bits}\n  7 0 {high}\nend\n"
                          + wrapper("values") + wrapper("values", "recover", recovery=True))
        for name in ("lookup", "recover"):
            module = f"{name}{bits}"
            roots[module] = (source, name)
            for x, result in ((0, 7), (1, 0), (2, high), (3, None), (MAX, None)):
                value = x if result is None and name == "recover" else result
                expected = "None" if value is None else f"Some({value}u64)"
                cases.append(f"assert_eq!({module}::evaluate({x}u64), {expected});")

    source = build / "cached.vive"
    source.write_text("""private proc cached in x:word ok = err =
  tabulate u8 3
  lt x 3 -> square outside
square:
  mul x x x
  return ok
outside:
  eq x 7 -> refused wide
refused:
  set x 99
  return err
wide:
  add x x 1000
  return ok
end
""" + wrapper("cached", "run_cached", recovery=True) + wrapper("cached", "strict_cached"))
    roots.update(cached=(source, "run_cached"), strict=(source, "strict_cached"))
    entries = [arg for module, root in roots.items() for arg in (*root, build / f"{module}.rs")]
    subprocess.run([rust, "export-many", "--lib-dir", build, *entries], check=True, cwd=CORE)
    for x, value in ((0, 0), (1, 1), (2, 4), (3, 1003), (7, 99), (MAX, 999)):
        cases.append(f"assert_eq!(cached::evaluate({x}u64), Some({value}u64));")
        strict = "None" if x == 7 else f"Some({value}u64)"
        cases.append(f"assert_eq!(strict::evaluate({x}u64), {strict});")
    source.write_text(source.read_text().replace("mul x x x", "mul x x x\n  add x x 254"))
    failed = subprocess.run([rust, "export", "--lib-dir", build, source, "run_cached"],
                            capture_output=True, text=True, cwd=CORE)
    assert failed.returncode and not failed.stdout and "value 258 does not fit in u8" in failed.stderr
    main = build / "main.rs"
    modules = [f"mod {module};" for module in roots]
    main.write_text("\n".join(modules + ["fn main() {"] + cases + ["}"]))
    subprocess.run([rust, "rustc", "-L", build, "--edition=2021", "-O", main, "-o", build / "run"], check=True)
    subprocess.run([build / "run"], check=True)
    print(f"{len(cases)} checked Rust table outcomes")
