"""Run literal table hits, refusals and recovery through the checked Rust target."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from literals import CORE, MAX, wrapper

with TemporaryDirectory() as temp:
    build = Path(temp)
    source = build / "values.vive"
    modules, cases = [], []
    for bits in (8, 16, 32, 64):
        high = (1 << bits) - 1
        source.write_text(f"import storage\nprivate table values u{bits}\n  7 0 {high}\nend\n"
                          + wrapper("values") + wrapper("values", "recover", recovery=True))
        for name in ("lookup", "recover"):
            module = f"{name}{bits}"
            with (build / f"{module}.rs").open("w") as output:
                subprocess.run([CORE / ".lake/build/bin/nativeRust", "export", source, name],
                               stdout=output, check=True, cwd=CORE)
            modules.append(f"mod {module};")
            for x, result in ((0, 7), (1, 0), (2, high), (3, None), (MAX, None)):
                value = x if result is None and name == "recover" else result
                expected = "None" if value is None else f"Some({value}u64)"
                cases.append(f"assert_eq!({module}::evaluate({x}u64), {expected});")
    main = build / "main.rs"
    main.write_text("\n".join(modules + ["fn main() {"] + cases + ["}"]))
    subprocess.run(["rustc", "--edition=2021", "-O", main, "-o", build / "run"], check=True)
    subprocess.run([build / "run"], check=True)
    print(f"{len(cases)} checked Rust table outcomes")
