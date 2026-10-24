"""Run the Lean-emitted cleanup cases and native references with one C ABI."""
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FLAGS = ["-O3", "-march=x86-64-v3", "-fno-pic", "-fno-pie"]


def output(*args, cwd=ROOT):
    return subprocess.check_output(args, cwd=cwd, text=True)


def main():
    output("lake", "build", "Colang.Cleanup")
    with tempfile.TemporaryDirectory(prefix="colang-cleanup-") as tmp:
        tmp = Path(tmp)
        c = tmp / "cleanup.c"
        c.write_text(output("lake", "env", "lean", "--run", str(HERE / "Main.lean")))
        commands = {
            "colang": ["clang-18", "-std=c17", *FLAGS, "-c", c],
            "c++": ["clang++-18", "-std=c++17", *FLAGS, "-fno-exceptions", "-fno-rtti",
                    "-c", HERE / "guard.cpp"],
            "rust": ["rustc", "--edition=2021", "--crate-type=lib", "--emit=obj",
                     "-Copt-level=3", "-Ctarget-cpu=x86-64-v3", "-Ccodegen-units=1",
                     "-Crelocation-model=static", "-Cpanic=abort", HERE / "guard.rs"],
        }
        print(output("clang-18", "--version").splitlines()[0])
        print(output("rustc", "--version"))
        print("compiler\tmixed_B\tlive_B\tdead_B\tall_text_B\tbehavior")
        layouts = {}
        for name, command in commands.items():
            obj = tmp / f"{name}.o"
            output(*command, "-o", obj)
            exe = tmp / name
            output("clang-18", "-std=c17", *FLAGS, "-no-pie", HERE / "driver.c", obj, "-o", exe)
            behavior = output(exe).strip()
            symbols = {}
            for line in output("nm", "--defined-only", "-S", "-td", obj).splitlines():
                _, size, kind, symbol = line.split()
                if kind in ("T", "t"):
                    symbols[symbol] = int(size)
            sections = (line.split() for line in output("size", "-A", obj).splitlines())
            text_bytes = sum(int(parts[1]) for parts in sections if parts and parts[0].startswith(".text"))
            sizes = [symbols[f"cleanup_{variant}"] for variant in ("mixed", "live", "dead")]
            print(name, *sizes, text_bytes, behavior, sep="\t")
            if name in ("colang", "c++"):
                machine_code = tmp / f"{name}.text"
                output("objcopy", "-O", "binary", "-j", ".text", obj, machine_code)
                relocations = [line.split() for line in output("objdump", "-r", "-j", ".text", obj).splitlines()
                               if "R_X86_64" in line]
                layouts[name] = (machine_code.read_bytes(), relocations)
        code, relocs = layouts["colang"]
        cpp_code, cpp_relocs = layouts["c++"]
        print(f"Colang/C++ .text equal: {code == cpp_code} ({len(code)} bytes); "
              f"relocations equal: {relocs == cpp_relocs} ({len(relocs)} relocations)")


if __name__ == "__main__":
    main()
