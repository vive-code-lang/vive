#!/usr/bin/env python3
"""Build C-backed Rust modules and link their native archives into Rust callers."""
import argparse
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from contextlib import nullcontext
from functools import cache
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys
import tempfile
from uuid import uuid4

from native_artifacts import bind_rust
from native_build_inputs import locked, publish_if_changed, replace_if_changed, stamp
from native_objects import assemble_archive, build_rust_tool, compile_object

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


def member_flags(libraries, library, target, out):
    rust = os.environ.get("RUSTC", "rustc")
    probe = libraries / ".vive" / "rust-views"
    with locked(probe):
        build_rust_tool(CORE / "tools/rust_views.rs", probe, rust)
    # Each export gets offsets and an alloc type witness from its target compiler.
    # Keep the temporary source directory out of the witness's crate metadata.
    args = [probe, rust, target or "", out, view_crate(library),
            *shlex.split(os.environ.get("RUSTFLAGS", "")), f"--remap-path-prefix={out}=."]
    return subprocess.check_output(args, text=True).splitlines()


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


def map_batch(pool, action, items):
    apply = map if len(items) == 1 else pool.map
    return apply(action, items)


def emit_sources(pool, entries, directory, library, native, host, members, reuse):
    """Emit one checked C implementation and Rust interface per exported root."""
    options = [*(["--host", host] if host else []), *(["--members", members] if members else [])]
    groups = defaultdict(list)
    for i, (source, procedure, path) in enumerate(entries):
        groups[Path(source)].append((procedure, f"vive_{library}_{i}", path))

    def emit(group):
        source, roots = group
        pairs = [arg for proc, symbol, _ in roots for arg in (proc, symbol)]
        # Reordering entries can move a symbol between groups. Each group
        # retires obsolete companions only in its own directory.
        out = directory / pairs[1] if reuse else directory
        if reuse:
            bind_rust(native, source, out, pairs, options)
        else:
            subprocess.run([native, "bind-rust", *options, source, out, *pairs], check=True)
        return [(out / (symbol + ".c"), path) for _, symbol, path in roots]

    return [root for batch in map_batch(pool, emit, groups.items()) for root in batch]


def compile_workers(pool, roots, cc, flags):
    # Workers share the compiler and runtime headers. Refresh their stamps for each build.
    lookup = cache(stamp)

    def compile_unit(root):
        source, _ = root
        obj = source.with_suffix(".o")
        compile_object(source, obj, cc, flags, lookup=lookup)
        return obj

    return list(map_batch(pool, compile_unit, roots))


def build(entries, libraries, library, native=NATIVE, cc=None, cflags=(), goal=None, host=None, target=None, members=None):
    """Compile one native archive, then publish each entry's Rust interface."""
    named = bool(library)
    # Scratch modules may coexist with another version of the same procedure.
    library = library or ("vive_" + uuid4().hex)
    if not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", library):
        raise ValueError(f"invalid native library name {library!r}")
    archive = libraries / f"lib{library}.a"
    libraries.mkdir(parents=True, exist_ok=True)
    lock = locked(archive) if named else nullcontext()
    with lock, tempfile.TemporaryDirectory(dir=libraries, prefix=".build-") as tmp, ThreadPoolExecutor() as pool:
        out = Path(tmp)
        units = libraries / ".vive" / library if named else out
        roots = emit_sources(pool, entries, units, library, native, host, members, named)
        if members:
            cflags = [*cflags, *member_flags(libraries, library, target, out)]
        cc = cc or os.environ.get("CC", "clang")
        flags = ["-std=c11", "-Os" if goal == "size" else "-O3", "-fPIC", "-fexceptions", "-ffunction-sections", "-I", CORE / "runtime",
                 *(["--target=" + target] if target else []),
                 *shlex.split(os.environ.get("CFLAGS", "")), *cflags]
        modules = {}
        for unit, path in roots:
            source = unit.with_suffix(".rs").read_text()
            if members:
                source = require_views(source, library)
            modules[path] = source.replace('unsafe extern "C-unwind" {',
                f'#[link(name = "{library}", kind = "static")]\nunsafe extern "C-unwind" {{')

        objects = compile_workers(pool, roots, cc, flags)
        # Scratch exports discard the object and archive receipts with the staging directory.
        assemble_archive(archive if named else out / archive.name, objects)
        if not named:
            (out / archive.name).replace(archive)
        if members:
            witness = f"lib{view_crate(library)}.rlib"
            replace_if_changed(libraries / witness, out / witness)
        for output, source in modules.items():
            if output is None:
                sys.stdout.write(source)
            else:
                publish_if_changed(output, source.encode())


def main(args):
    if args and args[0] == "rustc":
        return rustc(args[1:])
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode", choices=("export", "export-many"))
    p.add_argument("entries", nargs="+")
    p.add_argument("--lib-dir", type=Path, default=LIBS)
    p.add_argument("--library", help="name the archive and reuse unchanged bindings and native workers")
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
    build(entries, a.lib_dir, a.library, goal=a.goal, host=a.host, target=a.target, members=a.members)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv[1:]))
    except subprocess.CalledProcessError as error:
        sys.exit(error.returncode)
