"""Run the pinned DefraDB storage crate with its stock, physical Core or checked Vive key reader."""
import argparse
from pathlib import Path
import shutil
import subprocess
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
PORT_REVISION = "55943b26ed1de6a2b16035995934688ecf4091a6"
CORE = ROOT / "core"
PIN = "76e33a06a85d4e5108a59f2aac92070df70e51de"


def extract(repo, revision, work, *paths):
    with tempfile.TemporaryFile() as archive:
        subprocess.run(["git", "-C", repo, "archive", revision, *paths], stdout=archive, check=True)
        archive.seek(0)
        with tarfile.open(fileobj=archive) as payload:
            payload.extractall(work, filter="data")


def control(source, entry):
    # The preserved physical workers predate explicit host visibility.
    text = source.read_text().replace(f"proc {entry} ", f"pub proc {entry} ", 1)
    source.write_text(text)
    return source, entry


def generate(bindings, name, source, entry):
    subprocess.run([CORE / ".lake/build/bin/nativeC", "bind-rust", source, bindings,
                    entry, name], check=True)
    return f'mod {name} {{ include!(concat!(env!("CARGO_MANIFEST_DIR"), "/vive-bindings/{name}.rs")); }}'


def replace_function(text, signature, new_definition):
    start = text.index(signature)
    end = text.index("\n}", start) + 2
    return text[:start] + new_definition + text[end:]


def install(storage, route, port, writer):
    bindings = storage / "vive-bindings"
    bindings.mkdir()
    for header in (CORE / "runtime").glob("*.h"):
        shutil.copyfile(header, bindings / header.name)
    shutil.copyfile(port / "build_bindings.rs", bindings / "build.rs")
    (storage / "build.rs").write_text('#[path="vive-bindings/build.rs"] mod bindings;\n'
                                      'fn main() { bindings::compile(&[]); }\n')
    utils = storage / "src/keys/utils/mod.rs"
    reader = (control(port / "uvarint/read.vive", "read_uvarint")
              if route == "core" else (HERE / "source.vive", "read"))
    module = generate(bindings, "vive_key_read", *reader)
    decode = ('vive_key_read::evaluate(buf).ok().map(|(width, value)| (width as usize, value))' if route == "core" else
              'let (tag, width, value) = vive_key_read::evaluate(buf).expect("checked key reader trapped");\n'
              '    (tag == 1).then_some((width as usize, value))')
    signature = "pub(crate) fn read_uvarint(buf: &[u8]) -> Option<(usize, u64)>"
    text = replace_function(utils.read_text(), signature, module + "\n" + signature + " {\n    " + decode + "\n}")
    if writer:
        if route == "core":
            modules = generate(bindings, "vive_key_encode", *control(port / "uvarint/encode.vive", "encode_uvarint"))
            host = (port / "uvarint/binding.rs").read_text()
            start = host.index("pub fn encode_uvarint_ascending(")
            encode = host[start:host.index("\n}", start) + 2].replace(
                "(_, prefix, payload, width) = encode::evaluate(value)",
                "(prefix, payload, width) = vive_key_encode::evaluate(value).unwrap()")
        else:
            modules = "\n".join(generate(bindings, "vive_key_" + name, HERE / "writer/source.vive", name)
                                for name in ("width", "write"))
            encode = (HERE / "writer/append.rs").read_text()
        text = replace_function(text, "pub fn encode_uvarint_ascending(", modules + "\n" + encode)
    utils.write_text(text)


def install_document_key(storage, route, work):
    bindings = storage / "vive-bindings"
    module = storage / "src/keys/vive_doc_index_key.rs"
    port = work / "ports/defradb/doc_index_key"
    subprocess.run(["git", "apply", port / "upstream.patch"], cwd=work, check=True)
    if route == "core":
        with (bindings / "vive_doc_index_key.c").open("w") as unit:
            subprocess.run([CORE / ".lake/build/bin/nativeC", "export", *control(port / "key.vive", "doc_index_key"), "vive_doc_index_key"], stdout=unit, check=True)
        shutil.copyfile(port / "binding.rs", module)
        return
    declaration = generate(bindings, "vive_doc_builder", HERE / "document-index/source.vive", "build")
    module.write_text(declaration + "\n" + (HERE / "document-index/binding.rs").read_text())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path, help="Git checkout containing the pinned Rust revision")
    parser.add_argument("route", choices=("stock", "core", "vive"))
    parser.add_argument("--writer", action="store_true", help="also substitute and test canonical writes")
    parser.add_argument("--document-index", action="store_true",
                        help="also substitute the document key and alias-prefix constructors using std.be")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="vive-storage-reader-") as directory:
        work = Path(directory)
        extract(args.upstream, PIN, work)
        port = work / "ports/defradb"
        assets = ("tests/upstream/uvarint.rs", "build_bindings.rs", "uvarint", "doc_index_key")
        extract(ROOT, PORT_REVISION, work, *("ports/defradb/" + name for name in assets))
        storage = work / "crates/storage"
        shutil.copyfile(port / "tests/upstream/uvarint.rs", storage / "tests/vive_uvarint.rs")
        shutil.copyfile(HERE / "consumer.rs", storage / "tests/vive_borrowed_suffix.rs")
        tests = ["--test", "vive_uvarint", "--test", "vive_borrowed_suffix"]
        writer = args.writer or args.document_index
        if writer:
            shutil.copyfile(HERE / "writer/consumer.rs", storage / "tests/vive_key_roundtrip.rs")
            tests.extend(["--test", "vive_key_roundtrip"])
        if args.route != "stock":
            install(storage, args.route, port, writer)
            if args.document_index:
                install_document_key(storage, args.route, work)
        cargo = ["cargo", "test", "--locked", "-p", "storage"]
        subprocess.run([*cargo, *tests], cwd=work, check=True)
        for selected in ("keys::utils::tests", "keys::doc_id_index::tests"):
            subprocess.run([*cargo, "--lib", selected], cwd=work, check=True)


if __name__ == "__main__":
    main()
