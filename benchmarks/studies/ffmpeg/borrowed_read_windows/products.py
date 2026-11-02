"""Build the historical borrowed Rust exports and their native comparison programs."""
import fcntl
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from benchmarks.studies.stdlib.utf8_marked.prepare import archive

HERE = Path(__file__).resolve().parent
LITERAL = "91dda59d680f7ab59a5c87506283f1d4b85bc7ac"
TABLE = "5b9ac38c10f6fce7028e39f7f8e4a4862e1f3d27"
WINDOW = "fb231fd0a26d7bcd3769912a75b3e0db3e0fb5b4"
TERMINAL = "7364d65a1be3325baafa1ac58bf1c8cbec307d68"
CORRECTED = "6fb2a1b0f8f258f5ca0bc5986db5965a404c3eed"
BEFORE = "b5df8260c36f9208b1617c1a51c9fc84aace0bed"
AFTER = "c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd"
ISSUERS = {
    "vive-loop": LITERAL, "vive-table": TABLE, "vive-window": WINDOW,
    "vive-terminal": TERMINAL, "vive-corrected": CORRECTED, "vive-clang": TABLE,
    "vive-gcc": TABLE, "parent": TABLE, "window": WINDOW, "terminal": TERMINAL,
    "corrected": CORRECTED, "before-rust": BEFORE, "after-rust": AFTER,
    "before-c": BEFORE, "after-c": AFTER,
}
HEADERS = {
    "apng_control": ("ports/ffmpeg/apng/parse.vive", 4, 0),
    "mov_stsc": ("ports/ffmpeg/mov/tables.vive", 1, 2),
    "opus_head": ("ports/ffmpeg/opus/packet.vive", 2, 4),
}


def run(command):
    subprocess.run(command, stdout=sys.stderr, check=True)


def staged(args, destination, revision, paths):
    if not destination.is_dir():
        destination.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=destination.parent) as temporary:
            source = Path(temporary) / "source"
            archive(args.repo, revision, paths, source)
            source.rename(destination)
    return destination


def compiler(args, revision, target):
    core = staged(args, args.cache / "issuers" / revision, revision, ["core"]) / "core"
    exe = core / ".lake/build/bin" / target
    if not exe.is_file():
        subprocess.run([args.lake, "build", target], cwd=core, stdout=sys.stderr, check=True)
    return exe, core


def crc_rust(args, role, directory, sources):
    hand = role == "rust"
    if hand:
        lines = [(HERE / "crc/hand.rs").read_text()]
    else:
        exe, _ = compiler(args, ISSUERS[role], "nativeRust")
        lines = []
        for bits in (8, 16):
            unit = directory / f"crc{bits}.rs"
            unit.write_bytes(subprocess.check_output([exe, "export", sources / "ports/ffmpeg/flac_framing.vive", f"flac_crc{bits}"]))
            lines.append(f'#[path="{unit.name}"] mod c{bits};')
    for bits in (8, 16):
        function = f"crc{bits}" if hand else f"c{bits}::evaluate"
        inputs = "input,start,stop" + (",seed" if bits == 16 else "")
        lines.extend([f'#[no_mangle] pub unsafe extern "C" fn crc{bits}_value(src:*const u8,len:usize,start:u64,stop:u64,seed:u64,out:&mut u64)->bool{{',
                      "let input=std::slice::from_raw_parts(src,len);",
                      f"match {function}({inputs}){{Some(x)=>{{*out=x;true}},None=>false}}", "}"])
    return lines


def header_rust(args, role, directory, sources):
    hand = role == "rust"
    if hand:
        lines = [f'#[path="{HERE / "headers/hand.rs"}"] mod hand;']
    else:
        exe, _ = compiler(args, ISSUERS[role], "nativeRust")
        lines = []
        for name, (source, _, _) in HEADERS.items():
            unit = directory / f"{name}.rs"
            unit.write_bytes(subprocess.check_output([exe, "export", sources / source, name]))
            lines.append(f'#[path="{unit.name}"] mod m_{name};')
    for name, (_, argc, outc) in HEADERS.items():
        function = f"hand::{name}" if hand else f"m_{name}::evaluate"
        inputs = ", ".join(("data", *"abcd"[:argc]))
        result = "()" if not outc else "(" + ",".join(f"r{i}" for i in range(outc)) + ")"
        writes = " ".join(f"out[{i}]=r{i};" for i in range(outc))
        lines.append(f'#[no_mangle] pub unsafe extern "C" fn {name}_value(p:*const u8,n:usize,a:u64,b:u64,c:u64,d:u64,out:&mut [u64;4])->bool{{\n'
                     f'let data=std::slice::from_raw_parts(p,n);match {function}({inputs}){{Some({result})=>{{{writes} true}},None=>false}}\n}}')
    return lines


def c_units(args, role, directory, sources):
    exe, core = compiler(args, ISSUERS[role], "nativeC")
    units = []
    for bits in (8, 16):
        name = f"vive_crc{bits}"
        emitted = subprocess.check_output([exe, "export", sources / "ports/ffmpeg/flac_framing.vive", f"flac_crc{bits}", name])
        inputs = "src,len,start,stop," + ("seed," if bits == 16 else "") + "out"
        wrapper = f"\nbool crc{bits}_value(const uint8_t*src,size_t len,uint64_t start,uint64_t stop,uint64_t seed,uint64_t*out){{return {name}({inputs});}}\n"
        unit = directory / f"native-{bits}.c"
        unit.write_bytes(emitted + wrapper.encode())
        units.append(unit)
    return units, core / "runtime"


def build_product(args, role, tier, sources):
    directory = args.cache / "products" / args.family / role / tier
    directory.mkdir(parents=True, exist_ok=True)
    native = role in ("vive-clang", "vive-gcc", "before-c", "after-c")
    cpp = role in ("clang-cpp", "gcc-cpp", "clang", "gcc")
    cc = (args.gcc if role == "vive-gcc" else args.cc) if native else (
        (args.gxx if role in ("gcc", "gcc-cpp") else args.cxx) if cpp else args.rustc)
    identity = {"compiler": subprocess.check_output([cc, "--version"], text=True).splitlines()[0],
                "driver_compiler": subprocess.check_output([args.gcc, "--version"], text=True).splitlines()[0],
                "issuer_revision": ISSUERS.get(role), "port_revision": sources.name, "role": role, "tier": tier}
    exe, receipt = directory / "profile", directory / "build.json"
    if exe.is_file() and receipt.is_file() and json.loads(receipt.read_text()) == identity:
        return exe
    if native or cpp:
        units, include = c_units(args, role, directory, sources) if native else ([HERE / args.family / "hand.cpp"], None)
        flags = ["-std=c11" if native else "-std=c++20", "-O3", "-fPIC", "-ffunction-sections",
                 "-fcf-protection=none", "-march=" + tier]
        if include:
            flags += ["-I", include]
        if cpp and args.family == "headers":
            flags += ["-fno-exceptions", "-fno-rtti"]
        objects = []
        for unit in units:
            obj = directory / (unit.stem + ".o")
            run([cc, *flags, "-c", unit, "-o", obj])
            objects.append(obj)
    else:
        lines = (crc_rust if args.family == "crc" else header_rust)(args, role, directory, sources)
        unit = directory / "root.rs"
        unit.write_text("#![allow(unused_variables)]\n" + "\n".join(lines) + "\n")
        obj = directory / (args.family + ".o")
        run([cc, "--edition=2021", "--crate-type=lib", "--emit=obj", "-Copt-level=3",
             "-Cpanic=abort", "-Crelocation-model=pic", "-Ctarget-cpu=" + tier, unit, "-o", obj])
        objects = [obj]
    driver = directory / "profile.o"
    run([args.gcc, "-O2", "-c", HERE / args.family / "profile.c", "-o", driver])
    linked = directory / "profile.new"
    run([args.gcc, "-no-pie", driver, *objects, "-o", linked])
    linked.replace(exe)
    receipt.write_text(json.dumps(identity, indent=2) + "\n")
    return exe


def programs(args, cells):
    if args.rustc is None:
        args.rustc = (subprocess.check_output(["rustup", "which", "--toolchain", "1.99.1", "rustc"], text=True).strip()
                      if shutil.which("rustup") else "rustc")
    args.cache.mkdir(parents=True, exist_ok=True)
    with (args.cache / "prepare.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        result = {}
        for arm, tier in sorted({(r["arm"], r["tier"]) for r in cells}):
            revision = ISSUERS[arm] if arm in ("before-rust", "after-rust", "before-c", "after-c") else CORRECTED
            sources = staged(args, args.cache / "source" / revision, revision, ["core/std", "ports/ffmpeg"])
            result[(arm, tier)] = build_product(args, arm, tier, sources)
        return result
