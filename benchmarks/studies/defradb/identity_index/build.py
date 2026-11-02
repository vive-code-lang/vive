#!/usr/bin/env python3
"""Rebuild the original DefraDB clients and checked native providers from public sources."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from issuers.emit import IDENTITY, apply_patch, generate, recovered_work, stage

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SRC = HERE / "source"
PINS = json.loads((HERE / "provenance.json").read_text())
RUST = PINS["upstream"]["revision"]
PORT = PINS["source"]["public_vive_port"]
INDEX = PINS["source"]["index_sources"]
IDENTITY_FILES = ("Cargo.lock", "crates/document/Cargo.toml", "crates/document/src/doc_id.rs",
                  "crates/defra-core/src/cid_encoding.rs")
CONDITIONS = "crates/query/src/planner/index_selection/conditions.rs"
BINDING = Path(CONDITIONS).with_name("vive_index_ranker_binding.rs")
SHA_BUILD = {"core-8d72": ("uuid-8d72.c", "8d72"), "core-49f2": ("uuid-49f2.c", "49f2")}
CID_BUILD = {"registered": "text-registered.c", "forwarded": "text-forwarded.c", "periodic": "text-periodic.c"}
NATIVE_INDEX = {"703": ("703/vive_rank_step.c", "703/vive_rank_finish.c"),
                "0839": ("0839/vive_rank_select.c",), "6236": ("6236/vive_rank_select.c",),
                "cc86": ("6236/vive_rank_select.c", "cc86/vive_rank_equal.c"),
                "bb92": ("6236/vive_rank_select.c", "cc86/vive_rank_equal.c")}


def run(*args, **kw):
    return subprocess.run([str(a) for a in args], check=True, **kw)


def git_file(repo, pin, name):
    return subprocess.check_output(["git", "-C", repo, "show", pin + ":" + name])


def write(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)


def apply(tree, diff):
    apply_patch(tree, diff, "--no-index", "--whitespace=nowarn")


def public_sources(repo, out):
    runtime = {"8d72": PINS["source"]["uuid-8d72.c"]["issuer"],
               "49f2": PINS["source"]["uuid-49f2.c"]["issuer"], "88de": PORT,
               **{k: INDEX[k] for k in ("703", "0839", "6236")}}
    for arm, pin in runtime.items():
        headers = ["values.h", "allocation.h"]
        if arm in ("49f2", "88de"):
            headers.append("vive_sha1_block.h")
        for header in headers:
            write(out / "runtime" / arm / header, git_file(repo, pin, "core/runtime/" + header))
    for arm in ("703", "0839", "6236"):
        for name in ("upstream.patch", "binding.rs", "rank.vive"):
            write(out / "rank" / arm / name, git_file(repo, INDEX[arm], "ports/defradb/index_ranker/" + name))
    for profile in ("cid_text", "docid_v5"):
        for name in (("upstream.patch", "text.vive", "encode.vive") if profile == "cid_text" else ("upstream.patch", "uuid.vive")):
            write(out / profile / name, git_file(repo, PORT, "ports/defradb/" + profile + "/" + name))
    write(out / "sha1/sha1.vive", git_file(repo, PORT, "ports/defradb/sha1/sha1.vive"))
    write(out / "LICENSE", git_file(repo, PORT, "LICENSE"))
    write(out / "NOTICE", git_file(repo, PORT, "NOTICE"))
    new_rank = out / "rank/cc86"
    write(new_rank / "ports/defradb/index_ranker/rank.vive", (out / "rank/6236/rank.vive").read_bytes())
    apply(new_rank, (SRC / "selector/cc86/rank-source.patch").read_bytes())


def upstream_tree(repo, tree):
    if tree.is_dir():
        return
    tree.mkdir(parents=True)
    with subprocess.Popen(["git", "-C", repo, "archive", RUST], stdout=subprocess.PIPE) as git:
        run("tar", "-xf", "-", "-C", tree, stdin=git.stdout)
        git.stdout.read()
        if git.wait():
            raise RuntimeError("Could not extract the pinned DefraDB Rust workspace")


def cargo_build(args, tree, target, release, packages, clean, tag):
    target.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    env.update(RUSTC=args.rustc, CARGO_TARGET_DIR=str(target), CARGO_BUILD_JOBS=str(args.jobs),
               CC=args.cc, CXX=args.cxx, RUSTFLAGS="", CARGO_INCREMENTAL="0")
    if "/" in args.rustc:
        env["PATH"] = str(Path(args.rustc).parent) + os.pathsep + env["PATH"]
    if args.cargo_home:
        env["CARGO_HOME"] = str(args.cargo_home.resolve())
    profile = ["--release"] if release else []
    if not release:
        env["CARGO_PROFILE_DEV_DEBUG"] = "0"
    cargo = [args.cargo]
    if not release:
        cargo += ["--config", "profile.dev.package.query.opt-level=3"]
    # Each native adapter has the same public Cargo package name. Remove the
    # changed crate products before each role, retaining compiled dependencies.
    if clean:
        run(*cargo, "clean", *profile, *[item for p in clean for item in ("-p", p)], env=env, cwd=tree)
    cmd = [*cargo, "build", "--locked", *profile, *[item for p in packages for item in ("-p", p)],
           "--message-format=json"]
    if args.offline:
        cmd.append("--offline")
    log = args.work / "logs" / (tag + ".jsonl")
    log.parent.mkdir(parents=True, exist_ok=True)
    with log.open("wb") as stream:
        run(*cmd, env=env, cwd=tree, stdout=stream)
    libs, native = {}, set()
    for line in log.read_text().splitlines():
        item = json.loads(line)
        if item["reason"] == "build-script-executed":
            native.update(item["linked_paths"])
        if item["reason"] == "compiler-artifact":
            if item["target"]["name"] == "serde_json" and "float_roundtrip" not in item["features"]:
                continue  # The pinned Rust workspace requests this feature for its query API.
            for file in item["filenames"]:
                if file.endswith(".rlib"):
                    libs[item["target"]["name"]] = Path(file)
    return libs, sorted(native)


def object_file(args, source, directory, headers=None, cpp=False):
    obj = directory / (source.stem + ".o")
    directory.mkdir(parents=True, exist_ok=True)
    flags = ["-I", headers] if headers else []
    run(args.cxx if cpp else args.cc, "-std=c++20" if cpp else "-std=c11", "-O2", "-fPIC",
        *flags, "-c", source, "-o", obj)
    return obj


def rust_client(args, source, output, libs, names, edition, extra=(), native=()):
    deps = libs["cid"].parent if "cid" in names else libs["schema"].parent
    argv = [args.rustc, "--edition=" + edition, "-C", "opt-level=3", "-L", "dependency=" + str(deps)]
    for name in names:
        argv += ["--extern", name + "=" + str(libs[name])]
    for path in native:
        argv += ["-L", path]
    output.parent.mkdir(parents=True, exist_ok=True)
    run(*argv, *extra, source, "-o", output)


def identity(args, staged):
    tree = args.work / "upstream-identity"
    upstream_tree(args.rust_repo, tree)
    source = SRC / "identity"
    units = args.work / "objects/identity"
    products = args.work / "products"
    target = args.work / "cargo/identity"
    emitted = args.work / "emitted/identity"
    objects = {arm: object_file(args, emitted / name, units, staged / "runtime" / header)
               for arm, (name, header) in SHA_BUILD.items()}
    objects["sha-text"] = object_file(args, emitted / "uuid-333a.c", units, staged / "runtime/88de")
    for arm, name in CID_BUILD.items():
        objects[arm] = object_file(args, emitted / name, units, staged / "runtime/88de")
    objects["cpp"] = object_file(args, source / "cid-text.cpp", units, cpp=True)

    def harness(directory, library, kind):
        run(args.cc, "-O2", source / (kind + "-bench.c"), "-L", directory,
            "-Wl,-rpath,$ORIGIN", "-l" + library, "-o", directory / ("scan-" + kind))

    def dso(libs, family, arm, native=(), inline=False):
        folder = products / family / arm
        wrapper = source / ("uuid-constructor.rs" if family == "sha" else "cid-constructor.rs")
        names = ["document", "cid"] + (["defra_core"] if family == "cid" else [])
        extra = ["--crate-type", "cdylib"] + (["--cfg", "inline_cid"] if inline else [])
        for obj in native:
            extra += ["-C", "link-arg=" + str(obj)]
        rust_client(args, wrapper, folder / "libcandidate.so", libs, names, "2021", extra)
        for kind in (("seed", "whole") if family == "sha" else ("text", "whole")):
            harness(folder, "candidate", kind)

    for role in ("stock", "checked", "hardware", "inline", "matched", "foreign"):
        for name in IDENTITY_FILES:
            write(tree / name, git_file(args.rust_repo, RUST, name))
        if role in ("checked", "inline", "foreign"):
            apply(tree, (staged / "docid_v5/upstream.patch").read_bytes())
        if role in ("hardware", "matched"):
            apply(tree, (source / "rustcrypto.patch").read_bytes())
        if role in ("inline", "matched", "foreign"):
            file = tree / IDENTITY_FILES[2]
            old = "data_cid.to_string().as_bytes()"
            assert file.read_text().count(old) == 1
            file.write_text(file.read_text().replace(old, "defra_core::cid_encoding::CidText::new(&data_cid).as_str().as_bytes()"))
        if role == "foreign":
            apply(tree, (staged / "cid_text/upstream.patch").read_bytes())
        libs, _ = cargo_build(args, tree, target, True, ["document"],
                              ["document", "defra-core"] if (target / "release").exists() else [], "identity-" + role)
        if role == "stock":
            dso(libs, "sha", "uuid-default")
        elif role == "checked":
            for arm in SHA_BUILD:
                dso(libs, "sha", arm, [objects[arm]])
            dso(libs, "cid", "display", [objects["sha-text"]])
        elif role == "hardware":
            dso(libs, "sha", "rustcrypto")
        elif role == "inline":
            dso(libs, "cid", "inline-rust", [objects["sha-text"]], True)
        elif role == "matched":
            dso(libs, "cid", "matched-rust", inline=True)
        else:
            for arm in (*CID_BUILD, "cpp"):
                dso(libs, "cid", arm, [objects["sha-text"], objects[arm]], True)
    for arm, name in (("openssl-evp", "openssl-evp.cpp"), ("openssl-stack", "openssl-stack.cpp")):
        folder = products / "sha" / arm
        folder.mkdir(parents=True, exist_ok=True)
        run(args.cxx, "-std=c++20", "-O2", "-shared", "-fPIC", source / name, "-lcrypto", "-o", folder / "libcandidate.so")
        harness(folder, "candidate", "seed")


def selectors(args, staged):
    tree = args.work / "upstream-selector"
    upstream_tree(args.rust_repo, tree)
    source = SRC / "selector"
    product = args.work / "products/selector"
    target = args.work / "cargo/selector"
    native_dir = tree / "crates/query/vive-native"
    allocator = args.work / "mimalloc"
    allocator.mkdir(exist_ok=True)
    (allocator / "Cargo.toml").write_text(
        '[package]\nname="selector-allocator"\nversion="0.1.0"\nedition="2021"\n'
        '[lib]\npath="lib.rs"\n[dependencies]\nmimalloc={version="=0.1.52",default-features=false}\n'
        '[profile.dev.package."*"]\nopt-level=2\n')
    (allocator / "lib.rs").write_text("pub use mimalloc::MiMalloc;\n")
    write(allocator / "Cargo.lock", git_file(args.rust_repo, RUST, "Cargo.lock"))
    # Cargo prunes the upstream workspace lock to the exact allocator dependency graph.
    prep = [args.cargo, "metadata", "--format-version", "1"]
    if args.offline:
        prep.append("--offline")
    env = dict(os.environ, RUSTC=args.rustc)
    if args.cargo_home:
        env["CARGO_HOME"] = str(args.cargo_home.resolve())
    run(*prep, cwd=allocator, env=env, stdout=subprocess.DEVNULL)
    allocator_target = args.work / "cargo/mimalloc"
    alloc_libs, alloc_native = cargo_build(args, allocator, allocator_target, False,
                                           ["selector-allocator"], [], "selector-mimalloc")
    for arm in ("upstream", "703", "0839", "6236", "cc86", "bb92"):
        write(tree / CONDITIONS, git_file(args.rust_repo, RUST, CONDITIONS))
        for path in (tree / BINDING, tree / "crates/query/build.rs"):
            path.unlink(missing_ok=True)
        if arm != "upstream":
            profile = "6236" if arm in ("cc86", "bb92") else arm
            patch = source / "cc86/conditions.patch" if arm in ("cc86", "bb92") else staged / "rank" / arm / "upstream.patch"
            binding = source / arm / "binding.rs" if arm in ("cc86", "bb92") else staged / "rank" / arm / "binding.rs"
            apply(tree, patch.read_bytes())
            shutil.copyfile(binding, tree / BINDING)
            shutil.copyfile(source / "build.rs", tree / "crates/query/build.rs")
            objects = [object_file(args, args.work / "emitted/selector" / arm / Path(path).name, args.work / "objects/selector" / arm,
                                   staged / "runtime" / profile) for path in NATIVE_INDEX[arm]]
            native_dir.mkdir(parents=True, exist_ok=True)
            archive = native_dir / "libvive_query.a"
            archive.unlink(missing_ok=True)
            run("ar", "rcs", archive, *objects)
        libs, paths = cargo_build(args, tree, target, False, ["query"],
                                  ["query"] if (target / "debug").exists() else [], "selector-" + arm)
        base = ["query", "schema", "serde_json"]
        flags = ["-C", "linker=" + args.cc]
        rust_client(args, source / "alloc_probe.rs", product / "alloc" / arm, libs, base, "2024", flags, paths)
        if arm == "upstream":
            continue
        clock = args.work / "linked/selector" / arm
        libs["mimalloc"] = alloc_libs["mimalloc"]
        allocator_dep = "dependency=" + str(allocator_target / "debug/deps")
        rust_client(args, source / "clock_probe.rs", clock, libs, base + ["mimalloc"], "2024",
                    flags, [*paths, *alloc_native, allocator_dep])
        for cohort, members in {"packed": ("703", "0839", "6236"), "cheap": ("703", "6236", "cc86"),
                                "inline": ("6236", "cc86", "bb92")}.items():
            if arm in members:
                dest = product / "orders" / cohort / arm
                dest.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(clock, dest)
                dest.chmod(0o755)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("step", choices=("stage", "emit", "identity", "selectors", "all"))
    p.add_argument("--work", required=True, type=Path)
    p.add_argument("--repo", type=Path, default=ROOT)
    p.add_argument("--rust-repo", type=Path, default=os.environ.get("DEFRA_RUST_REPO"))
    p.add_argument("--cargo-home", type=Path, default=os.environ.get("CARGO_HOME"))
    p.add_argument("--rustc", default="rustc")
    p.add_argument("--cargo", default="cargo")
    p.add_argument("--cc", default="clang-18")
    p.add_argument("--cxx", default="clang++-18")
    p.add_argument("--jobs", type=int, default=4)
    p.add_argument("--lake", default="lake")
    p.add_argument("--offline", action="store_true")
    args = p.parse_args()
    args.work = args.work.resolve()
    args.work = recovered_work(args.work)
    staged = args.work / "public"
    if not (staged / "NOTICE").is_file() or args.step == "stage":
        public_sources(args.repo, staged)
    if not (args.work / "issuers/9dba/staged").is_file() or args.step == "stage":
        stage(args.repo, args.work)
    if args.step == "stage":
        return
    issuers = ["0839"] if args.step == "selectors" else list(IDENTITY) if args.step == "identity" else ["0839", *IDENTITY]
    generate(args.work, args.lake, issuers)
    if args.step == "emit":
        return
    if args.rust_repo is None:
        p.error("Pass --rust-repo for a Git checkout of sourcenetwork/defradb.rs containing 76e33a06.")
    if args.step in ("all", "identity"):
        identity(args, staged)
    if args.step in ("all", "selectors"):
        selectors(args, staged)


if __name__ == "__main__":
    main()
