"""Materialize only the pinned query-policy arms in independent directories."""

import argparse
import json
from pathlib import Path
import shutil
import subprocess
import tarfile

HERE = Path(__file__).resolve().parent
RUST_PIN = "76e33a06a85d4e5108a59f2aac92070df70e51de"
VIVE_PIN = "c2be66d2fd9df4b24655e6d41ffdbdf43d6b28b3"
ARMS = ("original", "scalar", "native")
NATIVE_FLAGS = ("-std=c11", "-O2", "-fPIC", "-pthread")
EXPORTS = (
    ("limit/limit.vive", "limit_action", "vive_limit_action.rs"),
    ("cursor/forward.vive", "cursor_forward", "vive_cursor_forward.rs"),
    ("cursor/backward_next.vive", "backward_next", "vive_cursor_backward_next.rs"),
    ("cursor/backward.vive", "backward_row", "vive_cursor_backward_row.rs"),
    ("cursor/backward.vive", "backward_finish", "vive_cursor_backward_finish.rs"),
)


def command_runner(work):
    logs = work / "commands"
    logs.mkdir()
    records = work / "commands.jsonl"
    sequence = 0

    def run(*args, cwd, stdout=None):
        nonlocal sequence
        sequence += 1
        argv = [str(a) for a in args]
        prefix = logs / f"{sequence:03d}"
        output_path = prefix.with_suffix(".stdout")
        output = stdout if stdout is not None else output_path.open("wb")
        try:
            with prefix.with_suffix(".stderr").open("wb") as error:
                result = subprocess.run(argv, cwd=cwd, stdout=output, stderr=error)
        finally:
            if stdout is None:
                output.close()
        if stdout is not None:
            stdout.flush()
            shutil.copyfile(stdout.name, output_path)
        with records.open("a") as log:
            log.write(json.dumps({"argv": argv, "cwd": str(cwd), "exit": result.returncode,
                                  "stdout": str(output_path),
                                  "generated_output": str(stdout.name) if stdout is not None else None,
                                  "stderr": str(prefix.with_suffix(".stderr"))}) + "\n")
        result.check_returncode()

    return run


def archive_revision(archive, expected):
    revision = archive.pax_headers.get("comment")
    if revision != expected:
        raise ValueError(f"Expected Git archive {expected}, found {revision!r}")
    return revision


def source_delta(source, baseline):
    files = {str(path.relative_to(source)): path for path in source.rglob("*") if path.is_file()}
    changed = {}
    for name in sorted(files.keys() & baseline.keys()):
        content, mode = baseline[name]
        path = files[name]
        if path.read_bytes() != content or (path.stat().st_mode & 0o777) != mode:
            changed[name] = {"before_bytes": len(content), "after_bytes": path.stat().st_size}
    return {"added": {name: files[name].stat().st_size for name in sorted(files.keys() - baseline.keys())},
            "removed": sorted(baseline.keys() - files.keys()), "changed": changed}


def reference_tests(source, ports):
    plan = source / "crates/query/src/plan"
    tests = source / "crates/query/tests"
    (tests / "vive_limit").mkdir()
    shutil.copyfile(plan / "limit.rs", tests / "vive_limit/original.rs")
    (tests / "vive_cursor").mkdir()
    cursor = (plan / "cursor.rs").read_text()
    start = cursor.index("pub struct CursorPageInfo {")
    end = cursor.index("\n}", start) + 2
    (tests / "vive_cursor/original.rs").write_text(
        cursor[:start] + "pub use query::plan::CursorPageInfo;" + cursor[end:]
    )
    shutil.copyfile(ports / "limit/differential.rs", tests / "vive_limit.rs")
    shutil.copyfile(ports / "tests/cursor_node.rs", tests / "vive_cursor.rs")


def scalar_policy(source, ports, compiler, run):
    plan = source / "crates/query/src/plan"
    for relative, entry, output in EXPORTS:
        with (plan / output).open("w") as out:
            run(compiler, "export", ports / relative, entry, cwd=source, stdout=out)
    for name in ("forward", "backward"):
        shutil.copyfile(ports / f"cursor/{name}.rs", plan / f"vive_cursor_{name}_binding.rs")
    for name in ("limit", "cursor"):
        run("git", "apply", ports / name / "upstream.patch", cwd=source)


def native_policy(source, ports, core, compiler, cc, ar, run):
    query = source / "crates/query"
    plan = query / "src/plan"
    native = query / "vive-native"
    native.mkdir()
    sources = []
    for entry, symbol, module, adapter in (
        ("limit_action", "vive_limit_action", "vive_limit_action", "limit"),
        ("backward_next", "vive_backward_next", "vive_cursor_backward_next", "backward_next"),
    ):
        generated = native / f"{symbol}.c"
        with generated.open("w") as out:
            run(compiler, "export", ports / "native_query/borrowed.vive", entry, symbol,
                cwd=source, stdout=out)
        sources.append(generated)
        rust = plan / f"{module}.rs"
        rust.rename(plan / f"{module}_scalar.rs")
        rust.write_text(f"pub(super) use crate::plan::vive_query_native::{adapter}::{{evaluate, Host}};\n")
    objects = []
    for source_file in [*sources, core / "runtime/runtime.c"]:
        obj = native / f"{source_file.stem}.o"
        run(cc, *NATIVE_FLAGS, "-I", core / "runtime", "-c", source_file, "-o", obj, cwd=source)
        objects.append(obj)
    archive = native / "libvive_query.a"
    run(ar, "rcs", archive, *objects, cwd=source)
    shutil.copyfile(ports / "native_query/build.rs", query / "build.rs")
    shutil.copyfile(ports / "native_query/binding.rs", plan / "vive_query_native.rs")
    with (plan / "mod.rs").open("a") as out:
        out.write("\nmod vive_query_native;\n")
    return {"compiler": str(compiler), "cc": str(cc), "ar": str(ar),
            "flags": list(NATIVE_FLAGS), "include_directory": str(core / "runtime"),
            "headers": [str(core / "runtime" / name)
                        for name in ("vive_core.h", "runtime.h", "allocation.h")],
            "policy_source": str(ports / "native_query/borrowed.vive"),
            "runtime_source": str(core / "runtime/runtime.c"),
            "archive": str(archive), "archive_members": [obj.name for obj in objects],
            "build_script": str(query / "build.rs"), "binding": str(plan / "vive_query_native.rs")}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("--rust-archive", type=Path, required=True)
    vive = parser.add_mutually_exclusive_group(required=True)
    vive.add_argument("--vive", type=Path, help="Prevalidated extracted frozen c2 Vive tree")
    vive.add_argument("--vive-archive", type=Path, help="Git archive of the frozen c2 Vive inputs")
    parser.add_argument("--native-c", type=Path, required=True)
    parser.add_argument("--native-rust", type=Path, required=True)
    parser.add_argument("--cc", default="clang", help="Native C compiler; use the pinned Clang path")
    parser.add_argument("--node", type=Path, default=HERE / "node.rs", help="Common node fixture source")
    args = parser.parse_args()
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    for arm in ARMS:
        root = work / arm
        root.mkdir(exist_ok=True)
        target = root / "target"
        target.mkdir(exist_ok=True)
        if any(target.iterdir()):
            raise RuntimeError(f"The independent target must start empty: {target}")
        if (root / "source").exists():
            raise RuntimeError(f"The source directory must be new: {root / 'source'}")
    run = command_runner(work)
    node = work / "node.rs"
    shutil.copyfile(args.node.resolve(), node)
    if args.vive_archive:
        vive_root = work / "frozen-vive"
        vive_root.mkdir()
        with tarfile.open(args.vive_archive.resolve()) as archive:
            vive_revision = archive_revision(archive, VIVE_PIN)
            archive.extractall(vive_root, filter="data")
        vive_input = {"archive": str(args.vive_archive.resolve()), "git_revision": vive_revision}
    else:
        vive_root = args.vive.resolve()
        vive_input = {"directory": str(vive_root), "revision_precondition": VIVE_PIN}
    ports = vive_root / "ports/defradb"
    core = vive_root / "core"
    native_c = args.native_c.resolve()
    native_rust = args.native_rust.resolve()
    cc = Path(shutil.which(args.cc) or args.cc).resolve()
    ar = Path(shutil.which("ar") or "ar").resolve()
    deltas = {}
    native_inputs = None
    with tarfile.open(args.rust_archive.resolve()) as archive:
        rust_revision = archive_revision(archive, RUST_PIN)
        baseline = {member.name: (archive.extractfile(member).read(),
                                  tarfile.data_filter(member, str(work / "original/source")).mode)
                    for member in archive.getmembers() if member.isfile()}
        for arm in ARMS:
            source = work / arm / "source"
            source.mkdir()
            archive.extractall(source, filter="data")
            reference_tests(source, ports)
            if arm != "original":
                scalar_policy(source, ports, native_rust, run)
            if arm == "native":
                native_inputs = native_policy(source, ports, core, native_c, cc, ar, run)
            examples = source / "crates/query/examples"
            examples.mkdir(exist_ok=True)
            shutil.copyfile(node, examples / "vive_query_policy.rs")
            deltas[arm] = source_delta(source, baseline)
    manifest = {
        "rust_revision": rust_revision,
        "rust_archive": str(args.rust_archive.resolve()),
        "archive_permission_policy": "tarfile data filter",
        "vive_revision": VIVE_PIN,
        "vive_inputs": vive_input,
        "vive_source": str(vive_root),
        "native_rust": str(native_rust),
        "native_c": str(native_c),
        "node_source": str(args.node.resolve()),
        "node_snapshot": str(node),
        "arms": {arm: {"source": str(work / arm / "source"),
                       "target": str(work / arm / "target"),
                       "source_delta": deltas[arm]} for arm in ARMS},
        "native_inputs": native_inputs,
        "commands": str(work / "commands.jsonl"),
        "status": "sources materialized and native archive compiled; Rust arms not built or measured",
    }
    (work / "materialized.json").write_text(json.dumps(manifest, indent=2) + "\n")


if __name__ == "__main__":
    main()
