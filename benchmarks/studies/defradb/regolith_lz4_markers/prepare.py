"""Build the real Regolith/lz4_flex examples and their source-specific overlap workers."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tarfile

from benchmarks.source_patches import apply_patch
from benchmarks.studies.defradb import marker_issuers
from benchmarks.studies.defradb.regolith_source import stage_stock, production_closure, verify_production
from benchmarks.toolchain_sources import archive, build_issuer, prepare_core

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
OPS = HERE / "operators"
PORT = "f8aeba1fe7e9a840dc73aff2829f0508ef125ff9"
PUBLIC = "2ad74a87afa945bea05b9b49b5594b41efdd9770"
PINS = {"held": "e43ad3bf", "periodic": "f748260b", "joined": "f13ca28b", "composed": "33bac1626"}
FROZEN = {"before": "b5df8260c36f9208b1617c1a51c9fc84aace0bed",
          "after": "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd"}
BLOCK = "ports/defradb/regolith_lz4"
MEMBERS = [BLOCK + "/expand.vive", BLOCK + "/bridge/Cargo.toml",
           BLOCK + "/bridge/lib.rs", BLOCK + "/upstream.patch"]

ORIGINAL_SINK = """    let (uncompressed_size, input) = super::uncompressed_size(input)?;
    decompress(input, uncompressed_size)"""
PREFIX_SINK = """    let (uncompressed_size, input) = super::uncompressed_size(input)?;
    #[cfg(feature = "safe-encode")]
    {
        let mut output = crate::sink::PrefixSink::new(uncompressed_size);
        decompress_internal::<false, _>(input, &mut output, b"")?;
        Ok(output.finish())
    }
    #[cfg(not(feature = "safe-encode"))]
    decompress(input, uncompressed_size)"""


def cargo_metadata(src, args, env):
    flags = ["--offline"] if args.offline else []
    return json.loads(subprocess.check_output([args.cargo, "metadata", *flags, "--format-version", "1",
                    "--filter-platform", "x86_64-unknown-linux-gnu"], cwd=src, env=env))


def sources(args, work, env, variant):
    src_root = work / "sources"
    src_root.mkdir(exist_ok=True)
    stock = stage_stock(args.regolith, args.defra, src_root / "stock")
    meta = work / "stock-metadata.json"
    if not meta.is_file():
        info = cargo_metadata(stock, args, env)
        verify_production(info)
        meta.write_text(json.dumps(info))
    info = json.loads(meta.read_bytes())
    if not (stock / "examples/vive_lz4_replay.rs").is_file():
        shutil.copyfile(OPS / "replay.rs", stock / "examples/vive_lz4_replay.rs")
    if variant == "stock":
        return stock
    src = src_root / variant
    if (src / "prepared.json").is_file():
        return src
    port = work / "port"
    if not (port / BLOCK / "expand.vive").is_file():
        port.mkdir(exist_ok=True)
        archive(args.repo, PORT, MEMBERS, port)
    package = next(p for p in info["packages"] if p["name"] == "lz4_flex" and p["version"] == "0.11.6")
    library = work / ("lz4-" + variant)
    shutil.copytree(Path(package["manifest_path"]).parent, library, dirs_exist_ok=True)
    bridge = variant in ("full", "vive", "spare")
    if bridge:
        shutil.copytree(port / BLOCK / "bridge", library / "vive-regolith-lz4", dirs_exist_ok=True)
        apply_patch(library, port / BLOCK / "upstream.patch", "--no-index", "--whitespace=nowarn")
    if variant != "full":
        bodies = json.loads((OPS / "match-bodies.json").read_bytes())
        body = bodies.get(variant)
        if variant == "spare":
            with (library / "vive-regolith-lz4/lib.rs").open("a") as out:
                out.write("\n" + (OPS / "append.rs").read_text())
            body = ('vive_regolith_lz4::append_match(&mut self.bytes, start, num_bytes)'
                    '.expect("checked LZ4 match extent");')
        with (library / "src/sink.rs").open("a") as out:
            out.write("\n" + (OPS / "sink.rs").read_text().replace("MATCH_BODY", body))
        module = library / "src/block/decompress_safe.rs"
        text = module.read_text()
        if text.count(ORIGINAL_SINK) != 1:
            raise RuntimeError("the pinned size-prefixed LZ4 entry point is missing")
        module.write_text(text.replace(ORIGINAL_SINK, PREFIX_SINK))
    shutil.copytree(stock, src, dirs_exist_ok=True)
    with (src / "Cargo.toml").open("a") as out:
        out.write("lz4_flex = { path = " + json.dumps(str(library)) + " }\n")
    resolved = production_closure(cargo_metadata(src, args, env))
    reference = production_closure(info)
    stable = lambda rows: [r for r in rows if r["name"] not in ("lz4_flex", "vive-regolith-lz4")]
    if stable(resolved) != stable(reference) or len(resolved) != 47 + int(bridge):
        raise RuntimeError(f"changed Rust76 production packages in {variant}")
    (src / "prepared.json").write_text(json.dumps(resolved, indent=2) + "\n")
    return src


def worker_core(args, role, emit):
    pin = PINS.get(role, role)
    if pin in args.cores:
        core = args.cores[pin]
    elif role in FROZEN or role == "public":
        revision = FROZEN.get(role, PUBLIC)
        core = (build_issuer(args.repo, args.cache / "compilers", revision, args.lake) if emit
                else prepare_core(args.repo, args.cache / "compilers", revision))
    elif emit:
        return marker_issuers.compiler(args.repo, args.cache / "compilers", pin, args.lake)
    else:
        core = marker_issuers.source(args.repo, args.cache / "compilers", pin)
    return core / ".lake/build/bin/nativeC", core / "runtime"


def worker(args, work, role, cc):
    build = work / "providers" / "x86-64-v3"
    build.mkdir(parents=True, exist_ok=True)
    obj = build / (role + "-" + Path(cc).name + ".o")
    if obj.is_file() and not args.reissue:
        return obj
    leaf = ROOT / "benchmarks/cases/ports/defradb/db_regolith_match"
    abi = leaf.parent / "db_cbor_head"
    if role == "cpp":
        subprocess.run([args.cxx, "-std=c++20", "-O3", "-march=x86-64-v3", "-fPIC", "-I", abi,
                        "-Dcpp_db_regolith_match=vive_regolith_expand", "-c", leaf / "baseline.cpp",
                        "-o", obj], check=True)
        return obj
    if role == "rust":
        source = build / "regolith-control.rs"
        source.write_bytes((leaf / "baseline.rs").read_bytes().replace(
            b"rust_db_regolith_match", b"vive_regolith_expand"))
        shutil.copyfile(abi / "byte_abi.rs", build / "byte_abi.rs")
        subprocess.run([args.rustc, "--edition=2021", "--crate-type=lib", "--emit=obj",
                        "-Copt-level=3", "-Ctarget-cpu=x86-64-v3", "-Crelocation-model=pic",
                        "-Cpanic=abort", source, "-o", obj], check=True)
        return obj
    retained = (HERE / "composed-source-reissue.c" if role == "composed" else
                work / "inputs/providers" / (role + ".c"))
    emit = args.reissue or role in FROZEN or not retained.is_file()
    native, runtime = worker_core(args, role, emit)
    if emit:
        text = (work / "port" / BLOCK / "expand.vive").read_bytes()
        if role == "after":
            text = text.replace(b"import storage\n", b"")
        source = build / (role + ".vive")
        source.write_bytes(text)
        code = subprocess.check_output([native, "export", source, "expand_match", "vive_regolith_expand"])
        if retained.is_file() and retained.read_bytes() != code:
            raise RuntimeError(f"original C reissue differs for {role}")
        unit = build / (role + ".c")
        unit.write_bytes(code)
    else:
        unit = retained
    subprocess.run([cc, "-O3", "-march=x86-64-v3", "-fPIC", "-std=c11",
                    "-I", runtime, "-c", unit, "-o", obj], check=True)
    return obj


def example(args, variant, provider=None, cc=None):
    work = args.cache / "regolith-lz4-markers"
    work.mkdir(parents=True, exist_ok=True)
    inputs = work / "inputs"
    if not (inputs / "stock-neighbors.bin").is_file():
        with tarfile.open(HERE / "inputs.tar.gz") as packet:
            packet.extractall(inputs, filter="data")
    cc = cc or args.cc
    name = "-".join(x for x in (variant, provider, Path(cc).name) if x)
    binary = work / "programs" / "x86-64-v3" / name
    if binary.is_file() and not args.reissue:
        return binary, inputs
    binary.parent.mkdir(parents=True, exist_ok=True)
    env = os.environ | {"RUSTC": args.rustc, "CARGO_TARGET_DIR": str(args.cargo_target or work / "target")}
    if args.cargo_home:
        env["CARGO_HOME"] = str(args.cargo_home)
    src = sources(args, work, env, variant)
    mark = work / "measure.o"
    subprocess.run([args.cc, "-O3", "-c", OPS / "measure.c", "-o", mark], check=True)
    objects = [mark]
    if provider:
        objects.append(worker(args, work, provider, cc))
    flags = ["--offline"] if args.offline else []
    argv = [args.cargo, "rustc", *flags, "--locked", "--release", "-j", str(args.jobs),
            "-p", "regolith", "--message-format=json", "--example", "vive_lz4_replay", "--",
            "-C", "link-arg=-Wl,-Map," + str(binary) + ".map"]
    for obj in objects:
        argv.extend(["-C", "link-arg=" + str(obj)])
    log = subprocess.check_output(argv, cwd=src, env=env)
    products = [json.loads(line) for line in log.splitlines()]
    image = next(p["executable"] for p in products if p.get("target", {}).get("name") == "vive_lz4_replay"
                 and p.get("executable"))
    shutil.copy2(image, binary)
    (binary.parent / (name + ".json")).write_text(json.dumps(dict(argv=list(map(str,argv)),
                 source=str(src), image=image), indent=2) + "\n")
    return binary, inputs
