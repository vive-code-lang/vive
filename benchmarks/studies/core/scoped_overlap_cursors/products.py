"""Issue the original checked clients and link their measured C, C++ and Rust images."""
import gzip
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from benchmarks.studies.core.scoped_copy_observers.products import compiler, source_tree
from benchmarks.toolchain_sources import issuer_lock

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "source"
ORIGINAL = json.loads(gzip.decompress((HERE / "original.json.gz").read_bytes()))
PERIODIC = {"held": "periodic-held", "new": "inline-held"}
MUTABLE = {"held": "mutable-held", "new": "mutable-broad", "selected": "argument-copy"}


def run(argv, **kwargs):
    return subprocess.run(list(map(str, argv)), check=True, **kwargs)


def issue(args, family):
    target = args.cache / "scoped-overlap" / "issued" / family
    with issuer_lock(target):
        if target.is_dir():
            return target
        with tempfile.TemporaryDirectory(dir=target.parent) as scratch:
            out = Path(scratch) / "issued"
            out.mkdir()
            report = {}
            roles = PERIODIC if family == "periodic" else MUTABLE
            for arm, role in roles.items():
                core, program = compiler(args, role)
                dest = out / arm
                dest.mkdir()
                source = SOURCE / ("periodic-matrix.vive" if family == "periodic" else "argument-cursors.vive")
                expected = ORIGINAL["issued"][family + "-" + arm]
                if family == "periodic":
                    roots = ("copy_between", "copy_distinct", "copy_bounded", "copy_observed", "copy_reverse_updates")
                    argv = [program, "export-many", source, dest, *(v for name in roots for v in (name, "vive_" + name))]
                    run(argv, cwd=core, stdout=subprocess.PIPE)
                else:
                    argv = [program, "export", source, "copy_between", "vive_copy_between"]
                    with (dest / "vive_copy_between.c").open("wb") as output:
                        run(argv, cwd=core, stdout=output)
                sizes = {}
                for name, text in expected.items():
                    path = dest / name
                    if path.read_bytes() != text.encode():
                        raise ValueError(f"{family} {role} changed the retained {name}")
                    sizes[name] = path.stat().st_size
                report[arm] = {"role": role, "argv": list(map(str, argv)), "matching_emitted_bytes": sizes}
                name = "compiled" if family == "periodic" and arm == "new" else arm
                shutil.copyfile(dest / "vive_copy_between.c", out / (name + ".c"))
            if family == "mutable":
                runtime = source_tree(args, "argument-copy") / "runtime"
                for arm in ("new", "selected"):
                    with (out / (arm + ".c")).open("rb") as source:
                        run(["clang-18", "-O3", "-std=c11", "-march=x86-64-v3", "-I", runtime,
                             "-c", "-x", "c", "-", "-o", out / (arm + ".o")], stdin=source)
                report["selected_object_equals_broad"] = (out / "new.o").read_bytes() == (out / "selected.o").read_bytes()
                if not report["selected_object_equals_broad"]:
                    raise ValueError("selected and broad same-view objects differ")
            else:
                text = (out / "held.c").read_text()
                signature = text[text.index("bool vv_p_0("):].split(")", 1)[0] + ");"
                body = text[text.index("bool vive_copy_between("):]
                wrapper = '#include "values.h"\n' + signature.replace("vv_p_0", "control_worker") + "\n" + body.replace("vv_p_0", "control_worker")
                if wrapper != ORIGINAL["wrapper"]:
                    raise ValueError("the original public control wrapper changed")
                (out / "wrapper.c").write_text(wrapper)
            (out / "source.json").write_text(json.dumps(report, indent=2) + "\n")
            out.rename(target)
    return target


def rust_tools(args):
    rustc = args.rustc
    if rustc is None:
        home = Path(os.environ.get("RUSTUP_HOME", Path.home() / ".rustup"))
        rustc = home / "toolchains/1.97.1-x86_64-unknown-linux-gnu/bin/rustc"
        if not rustc.is_file():
            rustc = Path(subprocess.check_output(["rustup", "which", "--toolchain", "1.97.1", "rustc"], text=True).strip())
    version = subprocess.check_output([rustc, "--version"], text=True).strip()
    if not version.startswith("rustc 1.97.1 "):
        raise ValueError(f"expected the measured Rust 1.97.1 compiler, got {version}")
    root = Path(subprocess.check_output([rustc, "--print", "sysroot"], text=True).strip())
    return rustc, root / "lib/rustlib/x86_64-unknown-linux-gnu/bin/gcc-ld/ld.lld"


def periodic_program(args, role):
    recipe = ORIGINAL["builds"][role]
    target = args.cache / "scoped-overlap" / "programs" / role
    image = target / recipe["image"]
    with issuer_lock(target):
        if image.is_file():
            return image
        with tempfile.TemporaryDirectory(dir=target.parent) as scratch:
            out = Path(scratch) / "build"
            out.mkdir()
            if role.startswith("frozen/"):
                issued = issue(args, "periodic")
            else:
                issued = out / "abi"
                issued.mkdir()
                (issued / "wrapper.c").write_text(ORIGINAL["wrapper"])
            variables = {"source": SOURCE, "out": out, "issued": issued,
                         "runtime": source_tree(args, "inline-held") / "runtime"}
            if any("{rust" in token for argv in recipe["commands"] for token in argv):
                variables["rustc"], variables["rust_lld"] = rust_tools(args)
            commands = []
            for argv in recipe["commands"]:
                command = [token.format_map(variables) for token in argv]
                run(command)
                commands.append(command)
            (out / "build.json").write_text(json.dumps({"role": role, "commands": commands}, indent=2) + "\n")
            out.rename(target)
    return image


def mutable_program(args, role):
    peers = {"tuned-rust": "tuned-lto/rust-1.97.1", "tuned-clang++": "tuned-lto/clang-18-cpp"}
    if role in peers:
        return periodic_program(args, peers[role])
    issued = issue(args, "mutable")
    target = args.cache / "scoped-overlap" / "programs/mutable" / role
    image = target / role
    with issuer_lock(target):
        if not image.is_file():
            runtime = source_tree(args, MUTABLE[role]) / "runtime"
            with tempfile.TemporaryDirectory(dir=target.parent) as scratch:
                out = Path(scratch) / "build"
                out.mkdir()
                argv = ["clang-18", "-O3", "-std=c11", "-march=x86-64-v3", "-I", runtime,
                        issued / (role + ".c"), SOURCE / "driver.c", "-o", out / role]
                run(argv)
                (out / "build.json").write_text(json.dumps({"role": role, "argv": list(map(str, argv))}, indent=2) + "\n")
                out.rename(target)
    return image
