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


def generate(bindings, work, route, name, *, surface=None, control=None):
    if route == "core":
        source, entry = control
    else:
        surface_source, surface_entry = surface
        source = work / (name + ".vive")
        subprocess.run([ROOT / "surface/vive", "emit-core-export", surface_source, "--entry", surface_entry,
                        "--calls", route, "--output", source], check=True)
        entry = "surface_export"
    subprocess.run([CORE / ".lake/build/bin/nativeC", "bind-rust", source, bindings,
                    entry, name], check=True)
    return f'mod {name} {{ include!(concat!(env!("CARGO_MANIFEST_DIR"), "/vive-bindings/{name}.rs")); }}'


def replace_function(text, signature, new_definition):
    start = text.index(signature)
    end = text.index("\n}", start) + 2
    return text[:start] + new_definition + text[end:]


def install(storage, route, work, writer, be):
    bindings = storage / "vive-bindings"
    bindings.mkdir()
    for header in (CORE / "runtime").glob("*.h"):
        shutil.copyfile(header, bindings / header.name)
    shutil.copyfile(PORT / "build_bindings.rs", bindings / "build.rs")
    (storage / "build.rs").write_text('#[path="vive-bindings/build.rs"] mod bindings;\n'
                                      'fn main() { bindings::compile(&[]); }\n')
    utils = storage / "src/keys/utils/mod.rs"
    reader, writer_source, append = HERE / "source.vive", HERE / "writer/source.vive", HERE / "writer/append.rs"
    if be:
        source = ROOT / "surface/tests/stdlib/be/keys.vive"
        reader = writer_source = work / "be_storage_keys.vive"
        shutil.copyfile(source, reader)
        (work / "std").mkdir()
        shutil.copyfile(ROOT / "surface/std/be.vive", work / "std/be.vive")
        append = source.with_name("storage.rs")
    module = generate(bindings, work, route, "vive_key_read", surface=(reader, "read"),
                      control=(PORT / "uvarint/read.vive", "read_uvarint"))
    decode = ('let (complete, width, value) = vive_key_read::evaluate(buf);\n'
              '    complete.then_some((width as usize, value))' if route == "core" else
              'let (tag, width, value) = vive_key_read::evaluate(buf).expect("checked key reader trapped");\n'
              '    (tag == 1).then_some((width as usize, value))')
    signature = "pub(crate) fn read_uvarint(buf: &[u8]) -> Option<(usize, u64)>"
    text = replace_function(utils.read_text(), signature, module + "\n" + signature + " {\n    " + decode + "\n}")
    if writer:
        if route == "core":
            modules = generate(bindings, work, route, "vive_key_encode",
                               control=(PORT / "uvarint/encode.vive", "encode_uvarint"))
            host = (PORT / "uvarint/binding.rs").read_text()
            start = host.index("pub fn encode_uvarint_ascending(")
            encode = host[start:host.index("\n}", start) + 2].replace("encode::evaluate", "vive_key_encode::evaluate")
        else:
            modules = "\n".join(generate(bindings, work, route, "vive_key_" + entry,
                                         surface=(writer_source, entry))
                                for entry in ("width", "write"))
            encode = append.read_text()
        text = replace_function(text, "pub fn encode_uvarint_ascending(", modules + "\n" + encode)
    utils.write_text(text)


def install_document_key(storage, route, work):
    bindings = storage / "vive-bindings"
    module = storage / "src/keys/vive_doc_index_key.rs"
    port = PORT / "doc_index_key"
    subprocess.run(["git", "apply", port / "upstream.patch"], cwd=work, check=True)
    if route == "core":
        with (bindings / "vive_doc_index_key.c").open("w") as unit:
            subprocess.run([CORE / ".lake/build/bin/nativeC", "export", port / "key.vive",
                            "doc_index_key", "vive_doc_index_key"], stdout=unit, check=True)
        shutil.copyfile(port / "binding.rs", module)
        return
    source = work / "document_key.vive"
    shutil.copyfile(HERE / "document-index/source.vive", source)
    declaration = generate(bindings, work, route, "vive_doc_builder", surface=(source, "build"))
    module.write_text(declaration + "\n" + (HERE / "document-index/binding.rs").read_text())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path, help="Git checkout containing the pinned Rust revision")
    parser.add_argument("route", choices=("stock", "core", "inline", "shared"))
    parser.add_argument("--writer", action="store_true", help="also substitute and test canonical writes")
    parser.add_argument("--be", action="store_true", help="exercise the two-module std.be reader and writer")
    parser.add_argument("--document-index", action="store_true",
                        help="also substitute the document key and alias-prefix constructors using std.be")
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
        tests = ["--test", "vive_uvarint", "--test", "vive_borrowed_suffix"]
        be = args.be or args.document_index
        if args.writer or be:
            shutil.copyfile(HERE / "writer/consumer.rs", storage / "tests/vive_key_roundtrip.rs")
            tests.extend(["--test", "vive_key_roundtrip"])
        if args.route != "stock":
            install(storage, args.route, work, args.writer or be, be)
            if args.document_index:
                install_document_key(storage, args.route, work)
        cargo = ["cargo", "test", "--locked", "-p", "storage"]
        subprocess.run([*cargo, *tests], cwd=work, check=True)
        for selected in ("keys::utils::tests", "keys::doc_id_index::tests"):
            subprocess.run([*cargo, "--lib", selected], cwd=work, check=True)


if __name__ == "__main__":
    main()
