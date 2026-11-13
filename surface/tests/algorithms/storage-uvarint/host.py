"""Run the pinned DefraDB storage crate with its stock, Core, or Surface key reader."""
import argparse
from pathlib import Path
import shutil
import subprocess
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
PORT = ROOT / "ports/defradb"
CORE = ROOT / "core"
PIN = "76e33a06a85d4e5108a59f2aac92070df70e51de"


def install(storage, route, work):
    bindings = storage / "vive-bindings"
    bindings.mkdir()
    source, entry = PORT / "uvarint/read.vive", "read_uvarint"
    if route != "core":
        source, entry = work / "read.vive", "surface_export"
        subprocess.run([ROOT / "surface/vive", "emit-core-export", HERE / "source.vive",
                        "--entry", "read", "--calls", route, "--output", source], check=True)
    subprocess.run([CORE / ".lake/build/bin/nativeC", "bind-rust", source, bindings,
                    entry, "vive_key_read"], check=True)
    for header in (CORE / "runtime").glob("*.h"):
        shutil.copyfile(header, bindings / header.name)
    shutil.copyfile(PORT / "build_bindings.rs", bindings / "build.rs")
    (storage / "build.rs").write_text('#[path="vive-bindings/build.rs"] mod bindings;\n'
                                      'fn main() { bindings::compile(&[]); }\n')
    utils = storage / "src/keys/utils/mod.rs"
    text = utils.read_text()
    start = text.index("pub(crate) fn read_uvarint(")
    end = text.index("\n}", start) + 2
    decode = ('let (complete, width, value) = reader::evaluate(buf);\n'
              '    complete.then_some((width as usize, value))' if route == "core" else
              'let (tag, width, value) = reader::evaluate(buf).expect("checked key reader trapped");\n'
              '    (tag == 1).then_some((width as usize, value))')
    decoded = ('mod reader { include!(concat!(env!("CARGO_MANIFEST_DIR"), "/vive-bindings/vive_key_read.rs")); }\n'
               'pub(crate) fn read_uvarint(buf: &[u8]) -> Option<(usize, u64)> {\n    ' + decode + '\n}')
    utils.write_text(text[:start] + decoded + text[end:])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path, help="Git checkout containing the pinned Rust revision")
    parser.add_argument("route", choices=("stock", "core", "inline", "shared"))
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="vive-storage-reader-") as directory:
        work = Path(directory)
        archive = work / "upstream.tar"
        subprocess.run(["git", "-C", args.upstream, "archive", PIN, "-o", archive], check=True)
        with tarfile.open(archive) as source:
            source.extractall(work, filter="data")
        storage = work / "crates/storage"
        shutil.copyfile(PORT / "tests/upstream/uvarint.rs", storage / "tests/vive_uvarint.rs")
        shutil.copyfile(HERE / "consumer.rs", storage / "tests/vive_borrowed_suffix.rs")
        if args.route != "stock":
            install(storage, args.route, work)
        cargo = ["cargo", "test", "--locked", "-p", "storage"]
        subprocess.run([*cargo, "--test", "vive_uvarint", "--test", "vive_borrowed_suffix"], cwd=work, check=True)
        for selected in ("keys::utils::tests", "keys::doc_id_index::tests"):
            subprocess.run([*cargo, "--lib", selected], cwd=work, check=True)


if __name__ == "__main__":
    main()
