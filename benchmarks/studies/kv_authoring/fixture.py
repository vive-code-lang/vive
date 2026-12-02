"""Prepare separate packages from the two maintained durable KV implementations."""
from pathlib import Path
import re
import shutil
import subprocess
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
KV = HERE.parent / "durable_kv"


def rust_crates(root):
    # Preserve the independent implementation. Only split its top-level items,
    # expose the cross-crate interface, and put the map in its own Index.
    src = (root / "benchmarks/studies/durable_kv/service.rs").read_text()
    license_line = src.splitlines()[0] + "\n"

    def between(first, last):
        return src[src.index(first):src.index(last)]

    wire = between("const MAX_BODY", "const RUN") + between("const CRC", "struct Row")
    wire = re.sub(r"(?m)^( *)(const MAX_BODY|fn crc|struct Header|fn parse|op:|key_end:|end:)",
                  r"\1pub \2", wire)
    index = "use std::collections::HashMap;\n\n" + between("struct Row", "    file: File,")
    index = index.replace("struct Store", "#[derive(Default)]\npub struct Index")
    index += "}\n\nimpl Index {\n" + between("    fn apply", "    fn replay") + "}\n"
    for item in ("struct Row", "revision: u64,", "value: Vec<u8>,", "rows: HashMap", "fn apply("):
        index = index.replace(item, "pub " + item)
    journal = """use std::fs::{File, OpenOptions};
use std::io::{self, ErrorKind, Read, Seek, SeekFrom, Write};
use std::os::fd::AsRawFd;
use std::path::Path;
use index::Index;
use wire::{crc, Header, MAX_BODY};

""" + between('extern "C"', "    fn poll(") + "}\n\n" + between("// File::sync_all", "const MAX_BODY")
    journal += "pub struct Store {\n    table: Index,\n" + between("    file: File,", "    fn apply")
    journal += between("    fn replay", "struct Server")
    journal = journal.replace("rows: HashMap::new(), revision: 0", "table: Index::default()")
    for item in ("rows", "revision", "apply"):
        journal = journal.replace("self." + item, "self.table." + item)
    journal = journal.replace("fn open(", "pub fn open(").replace("fn request(", "pub fn request(")
    service = """use std::io::{self, ErrorKind, Read, Write};
use journal::Store;
use wire::{crc, Header, MAX_BODY};
""" + between("use std::net", "    fn flock") + between("    fn poll", "// File::sync_all")
    service += between("const RUN", "const CRC") + src[src.index("struct Server"):]
    return {name: license_line + body for name, body in
            dict(wire=wire, index=index, journal=journal, service=service).items()}


def snapshot(revision, dest):
    archive = subprocess.check_output(["git", "archive", "--format=tar", revision,
                                       "examples/durable-kv", "benchmarks/studies/durable_kv/service.rs"],
                                      cwd=ROOT)
    dest.mkdir()
    subprocess.run(["tar", "-xf", "-"], input=archive, cwd=dest, check=True)


def seed(language, dest, root=ROOT):
    dest.mkdir()
    if language == "vive":
        for path in (root / "examples/durable-kv").glob("*/*"):
            if path.suffix in (".vive", ".toml"):
                folder = dest / path.parent.name
                folder.mkdir(exist_ok=True)
                shutil.copyfile(path, folder / path.name)
    else:
        deps = {"journal": ["wire", "index"], "service": ["wire", "journal"]}
        for name, body in rust_crates(root).items():
            folder = dest / name
            folder.mkdir()
            target = '[[bin]]\nname = "kv"' if name == "service" else "[lib]"
            manifest = f'[package]\nname = "{name}"\nversion = "1.0.0"\nedition = "2021"\n'
            manifest += f'{target}\npath = "{name}.rs"\n[dependencies]\n'
            for dep in deps.get(name, []):
                manifest += f'{dep} = {{ path = "../{dep}" }}\n'
            (folder / "Cargo.toml").write_text(manifest)
            (folder / (name + ".rs")).write_text(body)


def sources(work):
    return {str(p.relative_to(work)): p.read_text() for p in sorted(work.glob("*/*"))
            if p.suffix in (".rs", ".vive")}


def build(language, work, cache):
    if language == "vive":
        exe = cache / "kv"
        cmd = [ROOT / "vive", "build", "service", "--bin", "kv", "--cache", cache, "-o", exe]
    else:
        exe = cache / "release/kv"
        cmd = ["cargo", "build", "--offline", "--release", "--manifest-path", "service/Cargo.toml",
               "--target-dir", cache]
    started = time.monotonic()
    proc = subprocess.run(cmd, cwd=work, capture_output=True, text=True)
    return exe, dict(seconds=time.monotonic() - started, exit=proc.returncode, stdout=proc.stdout, stderr=proc.stderr)
