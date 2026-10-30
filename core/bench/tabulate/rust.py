"""Run literal table hits, refusals and recovery through the checked Rust target."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from literals import CORE, MAX, wrapper

with TemporaryDirectory() as temp:
    build = Path(temp)
    source = build / "values.vive"
    modules, cases = [], []

    def emit(name, module):
        with (build / f"{module}.rs").open("w") as output:
            subprocess.run([CORE / ".lake/build/bin/nativeRust", "export", source, name],
                           stdout=output, check=True, cwd=CORE)
        modules.append(f"mod {module};")

    for bits in (8, 16, 32, 64):
        high = (1 << bits) - 1
        source.write_text(f"import storage\nprivate table values u{bits}\n  7 0 {high}\nend\n"
                          + wrapper("values") + wrapper("values", "recover", recovery=True))
        for name in ("lookup", "recover"):
            module = f"{name}{bits}"
            emit(name, module)
            for x, result in ((0, 7), (1, 0), (2, high), (3, None), (MAX, None)):
                value = x if result is None and name == "recover" else result
                expected = "None" if value is None else f"Some({value}u64)"
                cases.append(f"assert_eq!({module}::evaluate({x}u64), {expected});")

    source.write_text("""import storage
private proc cached in x:word ok = err =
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
    subprocess.run([CORE / ".lake/build/bin/nativeRust", "export-many",
                    source, "run_cached", build / "cached.rs",
                    source, "strict_cached", build / "strict.rs"], check=True, cwd=CORE)
    modules.extend(["mod cached;", "mod strict;"])
    for x, value in ((0, 0), (1, 1), (2, 4), (3, 1003), (7, 99), (MAX, 999)):
        cases.append(f"assert_eq!(cached::evaluate({x}u64), Some({value}u64));")
        strict = "None" if x == 7 else f"Some({value}u64)"
        cases.append(f"assert_eq!(strict::evaluate({x}u64), {strict});")
    source.write_text(source.read_text().replace("mul x x x", "mul x x x\n  add x x 254"))
    failed = subprocess.run([CORE / ".lake/build/bin/nativeRust", "export", source, "run_cached"],
                            capture_output=True, text=True, cwd=CORE)
    assert failed.returncode and not failed.stdout and "value 258 does not fit in u8" in failed.stderr
    main = build / "main.rs"
    main.write_text("\n".join(modules + ["fn main() {"] + cases + ["}"]))
    subprocess.run(["rustc", "--edition=2021", "-O", main, "-o", build / "run"], check=True)
    subprocess.run([build / "run"], check=True)
    print(f"{len(cases)} checked Rust table outcomes")
