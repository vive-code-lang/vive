"""Build the typed DefraDB ordering controls and observe their original object and heap boundaries."""
import json
import os
from pathlib import Path
import platform
import tempfile

from benchmarks.build import lake_for
from .common import HERE, PIN, ROOT, run, rust_repo, select_core
from .fifo_build import apply, git_archive
from .planner import CONDITIONS

HOST_COMPILER = "2a9bd21d8715cb4523086bd3f50c03bc857d261c"
SOURCE = ROOT / "core/bench/defradb-ordering"
PROBE = HERE / "ordering_source"
SYMBOLS = ("ordering_probe_original", "ordering_probe_early_reject", "ordering_probe_generated")
POLICIES = ("default", "inline-never", "inline-always-full")


def object_sizes(work):
    obj = work / "ordering_codegen_probe.o"
    if platform.system() != "Darwin":
        sizes = {cols[-1]: int(cols[1], 16) for line in run("nm", "-S", "--defined-only", obj).splitlines()
                 if len(cols := line.split()) == 4 and cols[-1] in SYMBOLS}
    else:
        # Mach-O nlist entries carry no size. Ask the assembler to evaluate each
        # function's end minus its start before any padding for the next symbol.
        assembly = (work / "ordering_codegen_probe.s").read_text()
        for symbol in SYMBOLS:
            start = assembly.index("\n_" + symbol + ":")
            end = assembly.index(".cfi_endproc", start)
            label = "_vive_size_" + symbol
            assembly = assembly[:end] + f".globl {label}\n.set {label}, . - _{symbol}\n\t" + assembly[end:]
        labeled = work / "symbol-extents.s"
        labeled.write_text(assembly)
        marked = work / "symbol-extents.o"
        run(os.environ.get("CC", "clang"), "-c", labeled, "-o", marked)
        sizes = {cols[-1].removeprefix("_vive_size_"): int(cols[0], 16)
                 for line in run("nm", marked).splitlines()
                 if len(cols := line.split()) == 3 and cols[-1].startswith("_vive_size_")}
    return {name: sizes[name] for name in SYMBOLS}


def cargo_products(source, target):
    records = run(os.environ.get("CARGO", "cargo"), "build", "--release", "--locked",
                  "--target-dir", target, "--message-format=json-render-diagnostics",
                  "-p", "query", "--example", "ordering_host_allocation", cwd=source)
    libraries = {}
    for line in records.splitlines():
        rec = json.loads(line)
        if rec["reason"] != "compiler-artifact":
            continue
        name = rec["target"]["name"]
        if name in ("query", "schema"):
            libraries[name] = next(Path(f) for f in rec["filenames"] if f.endswith(".rlib"))
        elif name == "ordering_host_allocation":
            executable = rec["executable"]
    return libraries, json.loads(run(executable))


from benchmarks.toolchain_sources import rust_interface


def codegen(work, policy, original, integration, libraries, rustc, source, link=()):
    work.mkdir(parents=True, exist_ok=True)
    wrapper = (PROBE / "probe.rs").read_text()
    early = (PROBE / "early_reject.rs").read_text()
    adapter = (integration / "ordering_pilot.rs").read_text()
    if policy == "inline-always-full":
        original = "#[inline(always)]\n" + original
        early = "#[inline(always)]\n" + early
    else:
        adapter = adapter.replace("#[inline(always)]\npub(super) fn evaluate",
                                  "pub(super) fn evaluate")
    if policy != "default":
        hint = "never" if policy == "inline-never" else "always"
        wrapper = wrapper.replace("#[unsafe(no_mangle)]", f"#[unsafe(no_mangle)]\n#[inline({hint})]")
    (work / "probe.rs").write_text(wrapper)
    (work / "early_reject.rs").write_text(early)
    (work / "original_helper.rs").write_text(original)
    (work / "ordering_pilot.rs").write_text(adapter)
    for name in ("ordering_host_binding.rs", "ordering_host_generated.rs"):
        (work / name).write_bytes((integration / name).read_bytes())
    (work / "helper_driver.rs").write_bytes((PROBE / "helper_driver.rs").read_bytes())
    flags = ["--edition=2024", "--crate-type=bin", "--crate-name", "ordering_codegen_probe",
             "-O", "-C", "overflow-checks=true", "-C", "codegen-units=1", "-C", "lto=fat",
             "-C", "embed-bitcode=yes", "-C", "strip=none", "--emit=asm,obj,link"]
    run(rustc, *link, *flags, "--out-dir", work, "-L", f"dependency={libraries['query'].parent}",
        "--extern", f"query={libraries['query']}", "--extern", f"schema={libraries['schema']}",
        work / "probe.rs", cwd=source)
    return observe_codegen(work, policy)


def observe_codegen(work, policy):
    check = json.loads(run(work / "ordering_codegen_probe", "--verify"))
    return {"policy": policy, "verification": check, "object_symbol_text_bytes": object_sizes(work)}


def host_module(out, args):
    if args.ordering_emission:
        artifact = args.ordering_emission
        issuer = json.loads((artifact / "report.json").read_text())["result"]["core_revision"]
        return issuer, (artifact / "default/ordering_host_generated.rs").read_text(), []
    link = []
    if args.core:
        core = select_core(args)
        revision = run("git", "-C", core, "rev-parse", "HEAD").strip()
        exporter, _, link = rust_interface(core)
        command = [exporter]
    else:
        issuer = out / "historical-issuer"
        git_archive(ROOT, HOST_COMPILER, issuer, "core/Vive", "core/Vive.lean", "core/RustHostMain.lean",
                    "core/lakefile.toml", "core/lake-manifest.json", "core/lean-toolchain",
                    "core/bench/defradb-ordering/host.vive")
        core = issuer / "core"
        lake = lake_for(ROOT / "core", None)
        run(lake, "build", "Vive.RustHost", cwd=core)
        command = [lake, "env", "lean", "--run", "RustHostMain.lean"]
        revision = HOST_COMPILER
    source = (ROOT / "ports/defradb/index_order_prefix/ordering.vive") if args.core else core / "bench/defradb-ordering/host.vive"
    module = run(*command, "export", source,
                 "ordering_host", cwd=core)
    return revision, module, link


def study(out, args):
    if args.ordering_products:
        products = args.ordering_products.resolve()
        producer = json.loads((products / "report.json").read_text())["result"]
        target = args.ordering_target or products / "target"
        allocation = json.loads(run(target / "release/examples/ordering_host_allocation"))
        controls = [observe_codegen(products / policy, policy) for policy in POLICIES]
        return {key: producer[key] for key in ("rust_revision", "rustc", "core_revision", "scope")} | {
            "product_mode": "prepared", "global_allocator": allocation, "controls": controls}
    upstream = rust_repo(args)
    revision, generated, link = host_module(out, args)
    conditions = run("git", "-C", upstream, "show", f"{PIN}:{CONDITIONS}")
    original = conditions[conditions.index("pub fn can_be_ordered_by_index("):
                          conditions.index("/// Equality-fixed scalar fields")].strip() + "\n"
    rustc = os.environ.get("RUSTC", "rustc")
    target = (args.ordering_target or out / "target").resolve()
    with tempfile.TemporaryDirectory(prefix="ordering-query-source-", dir=out) as tmp:
        source = Path(tmp)
        git_archive(upstream, PIN, source)
        apply(source, (SOURCE / "integration/direct/query-substitution.patch").read_text())
        integration = source / "crates/query/src/planner/index_selection"
        (integration / "ordering_host_generated.rs").write_text(generated)
        libraries, allocation = cargo_products(source, target)
        controls = [codegen(out / policy, policy, original, integration, libraries, rustc, source, link)
                    for policy in POLICIES]
        compiler = run(rustc, "-Vv", cwd=source).strip()
    return {"product_mode": "source-build", "rust_revision": PIN, "rustc": compiler, "core_revision": revision,
            "reused_qualified_emission": bool(args.ordering_emission), "global_allocator": allocation, "controls": controls,
            "scope": "The original Rust GlobalAlloc example marks four first calls and 40,000 repeated calls on the substituted public query helper. The three codegen policies use actual query/schema types, one fat-LTO codegen unit and overflow checks. Their symbol sizes cover the exported function bodies in the final compiler object, excluding alignment and shared code. The historical caller verifies ten cases per policy."}
