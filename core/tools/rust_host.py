#!/usr/bin/env python3
"""Build C-backed Rust modules and link their native archives into Rust callers."""
import argparse
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys
import tempfile
from uuid import uuid4

CORE = Path(__file__).resolve().parents[1]
LIBS = Path(os.environ.get("VIVE_RUST_LIB_DIR", CORE / ".lake/build/rust-host"))
NATIVE = Path(os.environ.get("VIVE_NATIVE_C", CORE / ".lake/build/bin/nativeC"))


def rustc(arguments, compiler=None, libraries=LIBS):
    target = os.environ.get("VIVE_RUST_TARGET")
    flags = ["--target", target] if target and not any(str(a).split("=")[0] == "--target" for a in arguments) else []
    return subprocess.run([compiler or os.environ.get("RUSTC", "rustc"), *flags,
                           "-L", str(libraries), *arguments]).returncode


def view_crate(library):
    return f"vive_{library}_views"


def require_views(module, library):
    # Rust checks the compiler, target and alloc type identities behind the native offsets.
    return module + f"""
mod target_views {{
    extern crate alloc;
    extern crate {view_crate(library)} as target;
    use self::alloc::{{string::String, vec::Vec}};
    const _: extern "C" fn(&String) -> usize = target::string_len;
    const _: extern "C" fn(&Vec<String>) -> usize = target::strings_len;
}}
"""


def emit_sources(entries, directory, library, native=NATIVE, *, hosts=None, members=None):
    """Emit one checked C implementation and Rust interface per exported root."""
    if not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", library):
        raise ValueError(f"invalid native library name {library!r}")
    groups = defaultdict(list)
    for i, (source, procedure, path) in enumerate(entries):
        groups[Path(source)].append((procedure, f"vive_{library}_{i}", path))
    def emit(group):
        source, roots = group
        host = (hosts or {}).get(source)
        member_file = (members or {}).get(source)
        cmd = [native, "bind-rust", *(["--host", host] if host else []),
               *(["--members", member_file] if member_file else []), source, directory]
        for procedure, symbol, _ in roots:
            cmd.extend([procedure, symbol])
        subprocess.run(cmd, check=True)
        if member_file:
            for _, symbol, _ in roots:
                module = directory / (symbol + ".rs")
                module.write_text(require_views(module.read_text(), library))
    with ThreadPoolExecutor() as pool:
        list(pool.map(emit, groups.items()))
    return [r for group in groups.values() for r in group]


def build(entries, libraries, library, native=NATIVE, cc=None, cflags=(), goal=None, host=None, target=None, members=None):
    """Compile one native archive, then publish each entry's Rust interface."""
    libraries.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=libraries, prefix=".build-") as tmp:
        out = Path(tmp)
        roots = emit_sources(entries, out, library, native, hosts={Path(s): host for s, _, _ in entries},
                             members={Path(s): members for s, _, _ in entries})
        if members:
            rust = os.environ.get("RUSTC", "rustc")
            probe = out / "rust-views"
            subprocess.run([rust, "--edition=2021", CORE / "tools/rust_views.rs", "-o", probe], check=True)
            flags = subprocess.check_output([probe, rust, target or "", out, view_crate(library), *shlex.split(os.environ.get("RUSTFLAGS", ""))], text=True)
            cflags = [*cflags, *flags.splitlines()]
        cc = cc or os.environ.get("CC", "clang")
        flags = ["-std=c11", "-Os" if goal == "size" else "-O3", "-fPIC", "-fexceptions", "-ffunction-sections", "-I", CORE / "runtime",
                 *(["--target=" + target] if target else []),
                 *shlex.split(os.environ.get("CFLAGS", "")), *cflags]
        def compile_unit(root):
            obj = out / (root[1] + ".o")
            subprocess.run([cc, *flags, "-c", obj.with_suffix(".c"), "-o", obj], check=True)
            return obj
        with ThreadPoolExecutor() as pool:
            objects = list(pool.map(compile_unit, roots))
        archive = f"lib{library}.a"
        subprocess.run([os.environ.get("AR", "ar"), "rcs", out / archive, *objects], check=True)
        modules = {}
        for _, symbol, path in roots:
            source = (out / (symbol + ".rs")).read_text()
            modules[path] = source.replace('unsafe extern "C-unwind" {',
                f'#[link(name = "{library}", kind = "static")]\nunsafe extern "C-unwind" {{')
        if members:
            witness = f"lib{view_crate(library)}.rlib"
            (out / witness).replace(libraries / witness)
        (out / archive).replace(libraries / archive)
        return modules


def main(args):
    if args and args[0] == "rustc":
        return rustc(args[1:])
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode", choices=("export", "export-many"))
    p.add_argument("entries", nargs="+")
    p.add_argument("--lib-dir", type=Path, default=LIBS)
    p.add_argument("--library", help="name of the archive shared by these interfaces")
    p.add_argument("--target", default=os.environ.get("VIVE_RUST_TARGET"), help="Clang target triple for the Rust caller")
    p.add_argument("--host", help="concrete Rust host type as seen by the generated module")
    p.add_argument("--members", type=Path, help="borrow these struct members from the concrete host")
    p.add_argument("--goal", choices=("speed", "size"))
    a = p.parse_args(args)
    if a.members and not a.host:
        p.error("--members requires --host")
    if a.mode == "export":
        if len(a.entries) != 2:
            p.error("export takes SOURCE PROCEDURE")
        entries = [(*a.entries, None)]
    else:
        if len(a.entries) % 3:
            p.error("export-many takes SOURCE PROCEDURE MODULE.rs triples")
        entries = [(s, n, Path(f)) for s, n, f in zip(a.entries[::3], a.entries[1::3], a.entries[2::3])]
        if len({f.resolve() for _, _, f in entries}) != len(entries):
            p.error("export output paths must be distinct")
    # An unnamed scratch module can coexist with another version of the same procedure.
    library = a.library or ("vive_" + uuid4().hex)
    for output, source in build(entries, a.lib_dir, library, goal=a.goal, host=a.host, target=a.target, members=a.members).items():
        if output is None:
            sys.stdout.write(source)
        else:
            output.write_text(source)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv[1:]))
    except subprocess.CalledProcessError as error:
        sys.exit(error.returncode)
