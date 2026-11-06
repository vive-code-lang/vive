"""Materialize the Vive slices in a fresh checkout of the pinned Rust DefraDB."""

import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "core/tools"))
from rust_host import emit_sources, view_crate

SHA1 = HERE / "sha1/native_block.vive"
SHA256 = HERE / "sha256/instructions.vive"
PIN = "76e33a06a85d4e5108a59f2aac92070df70e51de"


def compile_checked_archive(crate: Path, core: Path, module: Path, procedure: str, symbol: str,
                            *, value_result: bool = False, assembly: Path | None = None) -> None:
    native = crate / "vive-native"
    native.mkdir(exist_ok=True)
    source = native / f"{symbol}.c"
    compiler = core / ".lake/build/bin/nativeC"
    flags = []
    if assembly:
        flags = ["--use-module", assembly.with_name("block.vive"), assembly.with_name("native_block.vive"),
                 "--trust-asm-module", assembly]
    if value_result:
        subprocess.run([compiler, "export-many", "--rust-bindings", module, native,
                        procedure, symbol, "--value-root", symbol, *flags], check=True)
    else:
        with source.open("w") as output:
            subprocess.run([compiler, "export", module, procedure, symbol, *flags], stdout=output, check=True)
    obj = source.with_suffix(".o")
    subprocess.run([os.environ.get("CC", "clang"), "-std=c11", "-O2", "-fPIC", "-I", core / "runtime",
                    "-c", source, "-o", obj], check=True)
    subprocess.run(["ar", "rcs", native / f"lib{symbol}.a", obj], check=True)


def install_core_archives(checkout: Path, args: argparse.Namespace) -> None:
    crate = checkout / "crates/defra-core"
    archives = []
    if args.cid_text_core:
        compile_checked_archive(crate, args.cid_text_core.resolve(), HERE / "cid_text/encode.vive", "encode", "vive_cid_text")
        shutil.copyfile(HERE / "cid_text/order.rs", crate / "tests/vive_cid_text.rs")
        subprocess.run(["git", "apply", HERE / "cid_text/upstream.patch"], cwd=checkout, check=True)
        archives.append("vive_cid_text")
    if args.block_sha256_core:
        compile_checked_archive(crate, args.block_sha256_core.resolve(), HERE / "block_sha256/digest.vive",
                                "block_sha256", "vive_block_sha256", assembly=SHA256 if args.native_providers else None)
        subprocess.run(["git", "apply", HERE / "block_sha256/upstream.patch"], cwd=checkout, check=True)
        shutil.copyfile(HERE / "block_sha256/digest.rs", crate / "tests/vive_block_sha256.rs")
        data = crate / "tests/data"
        data.mkdir(exist_ok=True)
        shutil.copyfile(HERE / "block_sha256/parent.cbor", data / "vive_block_sha256_parent.cbor")
        archives.append("vive_block_sha256")
    cid_frame_core = args.cid_frame_core or args.dag_cbor_cid_core
    if cid_frame_core:
        compile_checked_archive(crate, cid_frame_core.resolve(), HERE / "cid_frame/encode.vive",
                                "encode", "vive_cid_frame")
        subprocess.run(["git", "apply", HERE / "cid_frame/upstream.patch"], cwd=checkout, check=True)
        archives.append("vive_cid_frame")
    if args.dag_cbor_cid_core:
        subprocess.run(["git", "apply", HERE / "dag_cbor_cid/upstream.patch"], cwd=checkout, check=True)

    if args.dag_cbor_head_core:
        compile_checked_archive(crate, args.dag_cbor_head_core.resolve(), HERE / "dag_cbor_head/encode.vive",
                                "encode", "vive_dag_cbor_head")
        subprocess.run(["git", "apply", HERE / "dag_cbor_head/upstream.patch"], cwd=checkout, check=True)
        shutil.copyfile(HERE / "dag_cbor_head/block.rs", crate / "tests/vive_dag_cbor_head.rs")
        archives.append("vive_dag_cbor_head")
    if args.cid_parse_core:
        compile_checked_archive(crate, args.cid_parse_core.resolve(), HERE / "cid_parse/decode.vive",
                                "decode", "vive_cid_parse", value_result=True)
        shutil.copyfile(HERE / "cid_parse/binding.rs", crate / "src/vive_cid_parse.rs")
        subprocess.run(["git", "apply", HERE / "cid_parse/upstream.patch"], cwd=checkout, check=True)
        archives.append("vive_cid_parse")
    if args.lww_history_core:
        module = HERE / "dag_cbor_read"
        compile_checked_archive(crate, args.lww_history_core.resolve(), module / "lww_history.vive",
                                "lww_history", "vive_lww_history")
        shutil.copyfile(module / "commit_lineage.rs", crate / "src/commit_lineage.rs")
        subprocess.run(["git", "apply", module / "lww_history.patch"], cwd=checkout, check=True)
        archives.append("vive_lww_history")
    if args.delete_block_core:
        module = HERE / "genesis_block"
        compile_checked_archive(crate, args.delete_block_core.resolve(), module / "delete.vive",
                                "document_delete", "vive_document_delete", assembly=SHA256 if args.native_providers else None)
        shutil.copyfile(module / "native_delete.rs", crate / "src/document_delete.rs")
        subprocess.run(["git", "apply", module / "native_delete.patch"], cwd=checkout, check=True)
        archives.append("vive_document_delete")
    if not archives:
        return

    lines = ['fn main() {', '    let root = std::env::var("CARGO_MANIFEST_DIR").unwrap();',
             '    println!("cargo:rustc-link-search=native={root}/vive-native");']
    for name in archives:
        lines.extend([f'    println!("cargo:rustc-link-lib=static={name}");',
                      f'    println!("cargo:rerun-if-changed={{root}}/vive-native/lib{name}.a");'])
    (crate / "build.rs").write_text("\n".join([*lines, "}", ""]))


def install_block_verify(checkout: Path, core: Path, inbound: bool, native_providers: bool) -> None:
    crate = checkout / "crates/blockstore"
    compile_checked_archive(crate, core, HERE / "block_verify/verify.vive",
                            "block_verify", "vive_block_verify", assembly=SHA256 if native_providers else None)
    shutil.copyfile(HERE / "block_verify/build.rs", crate / "build.rs")
    subprocess.run(["git", "apply", HERE / "block_verify/upstream.patch"], cwd=checkout, check=True)
    if inbound:
        subprocess.run(["git", "apply", HERE / "block_verify/inbound.patch"], cwd=checkout, check=True)


def install_docid_v5(checkout: Path, core: Path, native_providers: bool) -> None:
    crate = checkout / "crates/document"
    compile_checked_archive(crate, core, HERE / "docid_v5/uuid.vive", "docid_v5", "vive_docid_v5",
                            assembly=SHA1 if native_providers else None)
    shutil.copyfile(HERE / "docid_v5/build.rs", crate / "build.rs")
    subprocess.run(["git", "apply", HERE / "docid_v5/upstream.patch"], cwd=checkout, check=True)


def install_native_query(checkout: Path, core: Path) -> None:
    query = checkout / "crates/query"
    native = query / "vive-native"
    native.mkdir()
    generated = native / "vive_rank_select.c"
    with generated.open("w") as output:
        subprocess.run([core / ".lake/build/bin/nativeC", "export", HERE / "index_ranker/rank.vive",
                        "rank_select", "vive_rank_select"], stdout=output, check=True)
    selection = query / "src/planner/index_selection"
    shutil.copyfile(HERE / "index_ranker/binding.rs", selection / "vive_index_ranker_binding.rs")
    shutil.copyfile(HERE / "index_ranker/selector.rs", query / "tests/vive_index_selector.rs")
    subprocess.run(["git", "apply", HERE / "index_ranker/upstream.patch"], cwd=checkout, check=True)
    subprocess.run(["git", "apply", HERE / "index_order_prefix/upstream.patch"], cwd=checkout, check=True)
    runtime = core / "runtime"
    objects = []
    for source in [generated, runtime / "runtime.c"]:
        obj = native / f"{source.stem}.o"
        subprocess.run([os.environ.get("CC", "clang"), "-std=c11", "-O2", "-fPIC", "-pthread", "-I", runtime,
                        "-c", source, "-o", obj], check=True)
        objects.append(obj)
    subprocess.run(["ar", "rcs", native / "libvive_query.a", *objects], check=True)
    shutil.copyfile(HERE / "native_query/build.rs", query / "build.rs")



def lower_surface(surface: Path, source: Path, entry: str, output: Path) -> None:
    subprocess.run([sys.executable, surface / "vive", "emit-core-export", source,
                    "--entry", entry, "--output", output], check=True)


def install_native_db(checkout: Path, core: Path, surface: Path | None) -> None:
    db = checkout / "crates/db"
    native = db / "vive-native"
    native.mkdir()
    exports = [("byte_compare", HERE / "unique_index/compare.vive", "byte_compare")]
    shutil.copyfile(HERE / "unique_index/binding.rs", db / "src/index/manager/vive_doc_id_order.rs")
    subprocess.run(["git", "apply", HERE / "unique_index/upstream.patch"], cwd=checkout, check=True)

    if surface:
        for entry in ("array_compatible", "doc_stream_action"):
            generated = native / f"{entry}.vive"
            lower_surface(surface, HERE / "surface" / f"{entry}.vive", entry, generated)
            exports.append((entry, generated, "surface_export"))
        shutil.copyfile(HERE / "surface/binding.rs",
                        db / "src/collection/vive_field_validation_array.rs")
        shutil.copyfile(HERE / "surface/doc_stream.rs", db / "src/read/autocommit/vive_doc_stream.rs")
        subprocess.run(["git", "apply", HERE / "surface/doc_stream.patch"], cwd=checkout, check=True)

    install_native_archive(db, core, exports)


def install_native_storage(checkout: Path, core: Path) -> None:
    storage = checkout / "crates/storage"
    (storage / "vive-native").mkdir()
    shutil.copyfile(HERE / "doc_index_key/binding.rs", storage / "src/keys/vive_doc_index_key.rs")
    subprocess.run(["git", "apply", HERE / "doc_index_key/upstream.patch"], cwd=checkout, check=True)
    install_native_archive(storage, core, [
        ("unique_owner_equal", HERE.parents[1] / "core/std/byte_order.vive", "byte_equal"),
        ("doc_index_key", HERE / "doc_index_key/key.vive", "doc_index_key"),
    ])


def install_native_archive(crate: Path, core: Path, exports: list[tuple[str, Path, str]]) -> None:
    native = crate / "vive-native"
    objects = []
    for entry, program, procedure in exports:
        source = native / f"{entry}.c"
        with source.open("w") as output:
            subprocess.run([core / ".lake/build/bin/nativeC", "export", program,
                            procedure, f"vive_{entry}"], stdout=output, check=True)
        obj = native / f"{entry}.o"
        subprocess.run([os.environ.get("CC", "clang"), "-std=c11", "-O2", "-fPIC", "-I", core / "runtime",
                        "-c", source, "-o", obj], check=True)
        objects.append(obj)
    subprocess.run(["ar", "rcs", native / f"libvive_{crate.name}.a", *objects], check=True)
    shutil.copyfile(HERE / "native_db/build.rs", crate / "build.rs")


def install(checkout: Path, compiler: Path, surface: Path, native: bool = False) -> None:
    operations = checkout / "crates/query/src/mapper/filter/eval"
    plan = checkout / "crates/query/src/plan"
    order = plan / "vive_order"
    order.mkdir()
    direction = order / "direction.vive"
    lower_surface(surface, HERE / "order_by/direction.vive", "directed", direction)
    crdt = checkout / "crates/crdt/src"
    collection = checkout / "crates/db/src/collection"
    index = checkout / "crates/db/src/index/manager"
    stored_index = checkout / "crates/storage/src/index"
    heads = checkout / "crates/db/src/block/builder"
    head_sets = checkout / "crates/storage/src/backends/regolith/merge"
    autocommit = checkout / "crates/db/src/write/autocommit"
    keys = checkout / "crates/storage/src/keys/utils"
    docid = checkout / "crates/defra-core/src"

    # Keep the exact original LimitNode for the in-process differential test.
    original = checkout / "crates/query/tests/vive_limit/original.rs"
    original.parent.mkdir()
    shutil.copyfile(plan / "limit.rs", original)
    # Both nodes implement the same PlanNode trait, whose return type names
    # the production CursorPageInfo. Reuse that type in the test-only copy.
    cursor_reference = (plan / "cursor.rs").read_text()
    dto = cursor_reference.index("pub struct CursorPageInfo {")
    end = cursor_reference.index("\n}", dto) + 2
    original = checkout / "crates/query/tests/vive_cursor/original.rs"
    original.parent.mkdir()
    original.write_text(cursor_reference[:dto] + "pub use query::plan::CursorPageInfo;" +
                        cursor_reference[end:])

    selection = checkout / "crates/query/src/planner/index_selection"
    shutil.copyfile(HERE / "index_order_prefix/borrowed.rs", selection / "vive_ordering.rs")
    for patch in ("index_order_prefix/borrowed.patch", "query_planner/scan_metadata.patch"):
        subprocess.run(["git", "apply", HERE / patch], cwd=checkout, check=True)
    exports = [
        ("index_order_prefix/ordering.vive", "ordering_host", selection / "vive_ordering_generated.rs"),
        ("index_order_prefix/keys.vive", "ordering_keys", selection / "vive_ordering_keys.rs"),
        ("like/like.vive", "like_pattern", operations / "vive_like_generated.rs"),
        ("limit/limit.vive", "limit_action", plan / "vive_limit_action.rs"),
        ("order_by/order.vive", "ranked_words", order / "scalar.rs"),
        (direction, "surface_export", order / "direction.rs"),
        ("../../core/std/byte_order.vive", "byte_compare", order / "bytes.rs"),
        ("lww/merge.vive", "merge_action", crdt / "vive_lww_generated.rs"),
        ("counter_delta/checked.vive", "checked_value", crdt / "vive_counter_delta_generated.rs"),
        ("field_validation/field_validation.vive", "field_validation", collection / "vive_field_validation.rs"),
        ("field_validation/field_validation_array.vive", "field_validation_array", collection / "vive_field_validation_array.rs"),
        ("uvarint/encode.vive", "encode_uvarint", keys / "vive_uvarint_encode.rs"),
        ("uvarint/read.vive", "read_uvarint", keys / "vive_uvarint_read.rs"),
        ("cursor/forward.vive", "cursor_forward", plan / "vive_cursor_forward.rs"),
        ("cursor/backward_next.vive", "backward_next", plan / "vive_cursor_backward_next.rs"),
        ("cursor/backward.vive", "backward_row", plan / "vive_cursor_backward_row.rs"),
        ("cursor/backward.vive", "backward_finish", plan / "vive_cursor_backward_finish.rs"),
        ("head_priority/decode.vive", "head_priority", heads / "vive_head_priority_generated.rs"),
        ("head_set/operand.vive", "head_set_operand", head_sets / "vive_head_set_operand_generated.rs"),
        ("head_set/compose.vive", "head_set_compose", head_sets / "vive_head_set_compose_generated.rs"),
        ("upsert/action.vive", "upsert_action", plan / "mutation/vive_upsert_generated.rs"),
        ("stale_unique/action.vive", "stale_unique_action", index / "vive_stale_unique_generated.rs"),
        ("create_admission/admission.vive", "create_admission", autocommit / "vive_create_admission_generated.rs"),
        ("docid/parse.vive", "split_doc_id", docid / "vive_doc_id_split.rs"),
        ("docid/parse.vive", "doc_id_version", docid / "vive_doc_id_version.rs"),
    ]
    if not native:
        exports.append(("unique_delete/action.vive", "owner_equal", stored_index / "vive_unique_delete_generated.rs"))
    crates = {}
    for source, procedure, target in exports:
        crate = next(parent for parent in target.parents if (parent / "Cargo.toml").is_file())
        crates.setdefault(crate, []).append((HERE / source, procedure, target))
    for crate, entries in crates.items():
        directory = crate / "vive-bindings"
        directory.mkdir()
        # Compile from source in Cargo, using the consumer's target and profile.
        for header in (HERE.parents[1] / "core/runtime").glob("*.h"):
            shutil.copy(header, directory)
        hosts = {HERE / "index_order_prefix/ordering.vive": "super::DefraHost"}
        members = {HERE / "index_order_prefix/ordering.vive": HERE / "index_order_prefix/members.txt"}
        for _, symbol, target in emit_sources(entries, directory, "host_" + crate.name.replace("-", "_"), compiler,
                                               hosts=hosts, members=members):
            (directory / (symbol + ".rs")).replace(target)
        shutil.copyfile(HERE / "build_bindings.rs", directory / "build.rs")
        if any(source in members for source, _, _ in entries):
            shutil.copyfile(HERE.parents[1] / "core/tools/rust_views.rs", directory / "rust_views.rs")

    for source, target in [
        ("like/binding.rs", operations / "vive_like_binding.rs"),
        ("like/differential.rs", operations / "vive_like_differential.rs"),
        ("limit/differential.rs", checkout / "crates/query/tests/vive_limit.rs"),
        ("order_by/field_order.rs", plan / "field_order.rs"),
        ("lww/binding.rs", crdt / "vive_lww_binding.rs"),
        ("counter_delta/binding.rs", crdt / "vive_counter_delta_binding.rs"),
        ("field_validation/binding.rs", collection / "vive_field_validation_binding.rs"),
        ("head_priority/binding.rs", heads / "vive_head_priority.rs"),
        ("head_set/binding.rs", head_sets / "vive_head_set_operand.rs"),
        ("upsert/binding.rs", plan / "mutation/vive_upsert.rs"),
        ("stale_unique/binding.rs", index / "vive_stale_unique.rs"),
        ("unique_delete/binding.rs", stored_index / "vive_unique_delete.rs"),
        (f"unique_delete/{'native' if native else 'rust_host'}.rs", stored_index / "vive_unique_delete_policy.rs"),
        ("create_admission/binding.rs", autocommit / "vive_create_admission.rs"),
        ("uvarint/binding.rs", keys / "vive_uvarint_binding.rs"),
        ("cursor/forward.rs", plan / "vive_cursor_forward_binding.rs"),
        ("cursor/backward.rs", plan / "vive_cursor_backward_binding.rs"),
        ("tests/upstream/cursor_node.rs", checkout / "crates/query/tests/vive_cursor.rs"),
        ("docid/binding.rs", docid / "vive_doc_id_binding.rs"),
    ]:
        shutil.copyfile(HERE / source, target)
    for name in ("like", "limit", "order_by", "lww", "counter_delta", "field_validation", "uvarint", "cursor", "docid", "head_priority", "head_set", "create_admission", "upsert", "stale_unique", "unique_delete"):
        subprocess.run(["git", "apply", HERE / name / "upstream.patch"], cwd=checkout, check=True)


def test(checkout: Path, suites: list[str], ported: bool, surface: bool, go_view_truncate: bool = False) -> None:
    def cargo(*targets: str) -> None:
        subprocess.run(
            ["cargo", "test", "--locked", "--profile", "super-dev", *targets],
            cwd=checkout, check=True,
        )

    print(f"Testing {'Vive port' if ported else 'pinned Rust'}", flush=True)
    if "query" in suites:
        cargo("-p", "query", "--lib")
        if ported:
            cargo("-p", "query", "--test", "vive_limit", "--test", "vive_cursor")
    if "crdt" in suites:
        cargo("-p", "crdt")
    if "storage" in suites:
        cargo("-p", "storage")
    if "docid" in suites:
        cargo("-p", "defra-core", "-p", "document")
        cargo("-p", "db", "--test", "docid")
    if "db" in suites:
        cargo("-p", "db", "--test", "vive_query_port", "--test", "vive_head_priority")
        cargo("-p", "db", "--test", "block", "document_heads::")
        cargo("-p", "db", "--test", "vive_field_validation")
        if surface:
            cargo("-p", "db", "--test", "vive_doc_stream")
            cargo("-p", "db", "--test", "read", "autocommit_suite::")
        if go_view_truncate:
            cargo("-p", "db", "--test", "vive_view_truncate")
        cargo("-p", "db", "--test", "write", "--", "size_constraint::", "empty_arrays::", "identical_create::", "prepared_upsert_")
        cargo("-p", "db", "--test", "read", "limit_pushdown")
        cargo("-p", "db", "--test", "index", "--test", "merge", "--",
              "composite_lww_reseeds", "unique_index_twin_conflict", "unique_boundaries::")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path, help="local Git repository containing the Rust pin")
    parser.add_argument("output", type=Path, help="new directory for the runnable port")
    parser.add_argument("--native-c", type=Path,
                        default=HERE.parents[1] / "core/.lake/build/bin/nativeC")
    parser.add_argument("--native-providers", action="store_true",
                        help="use Vive SHA instructions in the selected checked hash archives")
    parser.add_argument("--docid-v5-core", type=Path,
                        help="derive content and seeded document UUIDs with checked Vive SHA-1")
    parser.add_argument("--block-verify-core", type=Path,
                        help="check stored SHA2-256 blocks on hash-on-read with checked Vive")
    parser.add_argument("--verify-inbound", action="store_true",
                        help="also check received block CIDs using --block-verify-core")
    parser.add_argument("--block-sha256-core", type=Path,
                        help="hash DAG-CBOR block bytes with checked Vive SHA-256")
    parser.add_argument("--dag-cbor-head-core", type=Path,
                        help="write canonical DAG-CBOR block item heads with checked Vive")
    parser.add_argument("--cid-parse-core", type=Path,
                        help="decode binary blockstore and merge-marker keys with checked Vive")
    parser.add_argument("--lww-history-core", type=Path,
                        help="read canonical unsigned LWW ancestors during commit-height index backfill")
    parser.add_argument("--delete-block-core", type=Path,
                        help="encode unsigned delete composites and their CIDs with checked Vive")
    parser.add_argument("--dag-cbor-cid-core", type=Path,
                        help="use checked binary CID frames in DAG-CBOR block links and storage keys")
    parser.add_argument("--cid-frame-core", type=Path,
                        help="write binary CID frames for block and head storage keys using checked Vive")
    parser.add_argument("--cid-text-core", type=Path,
                        help="use checked CIDv1 base32 text from this built Core checkout")
    parser.add_argument("--native-core", type=Path,
                        help="link checked Vive limit, backward cursor, index ranking and unique-index decisions with nativeC")
    parser.add_argument("--surface", type=Path,
                        help="Surface directory with vive; use its array and read-stream policies (requires --native-core)")
    parser.add_argument("--go-view-truncate", action="store_true",
                        help="clear the target collection's materialized view cache on whole-collection truncate")
    parser.add_argument("--go-create-status", action="store_true",
                        help="return HTTP 400 when a REST create matches a deleted document")
    parser.add_argument("--go-upsert", action="store_true",
                        help="record supplied upsert fields and filter the result of a zero-match create")
    parser.add_argument("--go-operation-names", action="store_true",
                        help="honor the selected mutation in explicit transactions and reject unknown operation names")
    parser.add_argument("--check", nargs="+", choices=["query", "crdt", "storage", "docid", "db"],
                        help="run these suites on the original and the integrated port")
    parser.add_argument("--go-operation-explain", action="store_true",
                        help="run named GraphQL explanations in their request or transaction")
    parser.add_argument("--guard-ffi-delete", action="store_true",
                        help="use the active-version guard for singular C collection deletion")
    args = parser.parse_args()
    if args.verify_inbound and not args.block_verify_core:
        parser.error("--verify-inbound requires --block-verify-core")
    if args.surface and not args.native_core:
        parser.error("--surface requires --native-core")
    checkout = args.output.resolve()
    subprocess.run(["git", "clone", "--no-checkout", args.upstream.resolve(), checkout], check=True)
    subprocess.run(
        ["git", "sparse-checkout", "set", ".cargo", "benches", "crates", "licenses", "proofs", "tools"],
        cwd=checkout, check=True,
    )
    subprocess.run(["git", "checkout", "--detach", PIN], cwd=checkout, check=True)
    shutil.copyfile(HERE / "tests/upstream/vive_query_port.rs", checkout / "crates/db/tests/vive_query_port.rs")
    shutil.copyfile(HERE / "tests/upstream/head_priority.rs", checkout / "crates/db/tests/vive_head_priority.rs")
    shutil.copyfile(HERE / "tests/upstream/field_validation.rs", checkout / "crates/db/tests/vive_field_validation.rs")
    shutil.copyfile(HERE / "lww/transactions.rs", checkout / "crates/crdt/tests/vive_lww.rs")
    shutil.copyfile(HERE / "tests/upstream/counter_delta.rs", checkout / "crates/crdt/tests/vive_counter_delta.rs")
    shutil.copyfile(HERE / "tests/upstream/uvarint.rs", checkout / "crates/storage/tests/vive_uvarint.rs")
    shutil.copyfile(HERE / "tests/upstream/unique_delete.rs", checkout / "crates/storage/tests/vive_unique_delete.rs")
    shutil.copyfile(HERE / "tests/upstream/docid.rs", checkout / "crates/defra-core/tests/vive_docid.rs")
    if args.surface:
        shutil.copyfile(HERE / "tests/upstream/doc_stream.rs", checkout / "crates/db/tests/vive_doc_stream.rs")
    if args.check:
        test(checkout, args.check, ported=False, surface=bool(args.surface))
    surface = args.surface.resolve() if args.surface else HERE.parents[1] / "surface"
    install(checkout, args.native_c.resolve(), surface, native=bool(args.native_core))
    install_core_archives(checkout, args)
    if args.block_verify_core:
        install_block_verify(checkout, args.block_verify_core.resolve(), args.verify_inbound, args.native_providers)
    if args.docid_v5_core:
        install_docid_v5(checkout, args.docid_v5_core.resolve(), args.native_providers)
    if args.native_core:
        core = args.native_core.resolve()
        install_native_query(checkout, core)
        install_native_db(checkout, core, surface if args.surface else None)
        install_native_storage(checkout, core)
    if args.go_view_truncate:
        subprocess.run(["git", "apply", HERE / "view_truncate/upstream.patch"], cwd=checkout, check=True)
        shutil.copyfile(HERE / "tests/upstream/view_truncate.rs", checkout / "crates/db/tests/vive_view_truncate.rs")
    if args.go_create_status:
        subprocess.run(["git", "apply", HERE / "create_admission/rest_status.patch"], cwd=checkout, check=True)
    if args.go_upsert:
        # The explain adapter uses the ordinary mutation executor for upserts.
        exclude = ["--exclude=crates/query/src/runner/explain/mutation.rs"] if args.go_operation_explain else []
        subprocess.run(["git", "apply", *exclude, HERE / "upsert/go_writes.patch", HERE / "upsert/go_results.patch",
                        HERE / "upsert/go_variables.patch"], cwd=checkout, check=True)
    if args.go_operation_names or args.go_operation_explain:
        subprocess.run(["git", "apply", HERE / "operation_names/upstream.patch"], cwd=checkout, check=True)
    subprocess.run(["git", "apply", HERE / "document_writes/upstream.patch"], cwd=checkout, check=True)
    if args.go_operation_explain:
        subprocess.run(["git", "apply", HERE / "operation_names/explain.patch"], cwd=checkout, check=True)
    if args.guard_ffi_delete:
        subprocess.run(["git", "apply", HERE / "ffi_delete/upstream.patch"], cwd=checkout, check=True)
    for script in checkout.glob("crates/*/vive-bindings/build.rs"):
        crate_script = script.parents[1] / "build.rs"
        prior = crate_script.read_text() if crate_script.exists() else "fn main() {\n}\n"
        modules = '#[path = "vive-bindings/build.rs"] mod vive_bindings;\n'
        flags = "&[]"
        if script.with_name("rust_views.rs").is_file():
            modules += '#[path = "vive-bindings/rust_views.rs"] mod rust_views;\n'
            unit = view_crate("host_" + crate_script.parent.name.replace("-", "_"))
            flags = f'&rust_views::cargo_flags("{unit}")'
        crate_script.write_text(modules + prior.replace("fn main() {", f"fn main() {{\n    vive_bindings::compile({flags});", 1))
    if args.check:
        test(checkout, args.check, ported=True, surface=bool(args.surface), go_view_truncate=args.go_view_truncate)
    print(f"Ported DefraDB checkout: {checkout}")


if __name__ == "__main__":
    main()
