"""Read original DefraDB artifacts without rebuilding a database or timing a kernel."""
import gzip
import importlib.util
from pathlib import Path
from .products import original as pinned_original
from .common import ROOT, RESEARCH, PIN, load, check_cli


def sections(elf):
    executable = sum(s["bytes"] for s in elf["sections"] if s["flags"] & 4)
    assert executable == elf["executable_section_bytes"]
    return {"file_bytes": elf["file_bytes"], "executable_section_bytes": executable,
            "file_padding_bytes": elf["file_padding_bytes"], "dynamic_libraries": elf["needed"],
            "segments": [{key: segment[key] for key in ("kind", "flags", "file_bytes")} for segment in elf["segments"]]}


def archived(_, args):
    records = []
    for language in ("go","rust"):
        original = load(ROOT / f"docs/vive/results/defra-baseline-{language}.json")
        for item in original["artifacts"]:
            records.append({"name": item["name"], "revision": original["commit"],
                            "capabilities": item["capabilities"], **sections(item["elf"])})
    ci = load(RESEARCH / "current-ci-metrics.json")
    size = ci["artifacts"]["size"]["members"]["bench-size.jsonl"][0]["data"]["groups"][0]
    assert size["unit"] == "B"
    return {"source": "archived upstream and repository-built binary measurements",
            "cli_artifacts": records, "upstream_revision": ci["source_commit"],
            "upstream_default_cli_and_wasm_bytes": {r["name"]: r["value"] for r in size["rows"]},
            "scope": "A release CLI and a standalone Wasm module have different capability roots. Installed libraries, browser JavaScript and runtime data are outside these file sizes."}


def live(out, args):
    spec = importlib.util.spec_from_file_location("vive_elf", ROOT / "experiments/artifacts.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    files = []
    rust=pinned_original(out,args,elf=True) if args.original or args.fetch_products else None
    for language, path, manifest in [("rust",rust,"rust"),("go",args.go,"go")]:
        if path is None: continue
        binary = check_cli(path, language)
        parsed = mod.inspect_elf(binary)
        record = load(ROOT / f"docs/vive/results/defra-baseline-{manifest}.json")
        files.append({"language":language, "input":str(binary), **sections(parsed),
                      **({"product_revision": PIN} if language == "rust" and args.fetch_products and not args.original else {}),
                      "archived_default_revision":record["commit"],
                      "archived_default_file_bytes":record["artifacts"][0]["elf"]["file_bytes"]})
    if args.wasm:
        payload = args.wasm.read_bytes()
        if payload[:4] != b"\0asm": raise ValueError("expected a WebAssembly module")
        item = {"format":"wasm", "input":str(args.wasm), "raw_bytes":len(payload),
                "gzip9_bytes":len(gzip.compress(payload,compresslevel=9,mtime=0))}
        try:
            import brotli
            item["brotli11_bytes"] = len(brotli.compress(payload,quality=11))
        except ImportError:
            pass
        files.append(item)
    if args.install_root:
        root=args.install_root.resolve()
        groups={}
        for path in sorted(root.rglob("*")):
            if path.is_symlink() or not path.is_file(): continue
            relative=path.relative_to(root)
            group=relative.parts[0] if len(relative.parts)>1 else "."
            entry=groups.setdefault(group,{"files":0,"logical_bytes":0})
            entry["files"]+=1
            entry["logical_bytes"]+=path.stat().st_size
        files.append({"format":"supplied installation tree","input":str(root),"top_level_directories":groups,
                      "files":sum(g["files"] for g in groups.values()),"logical_bytes":sum(g["logical_bytes"] for g in groups.values())})
    if not files: raise SystemExit("Pass a saved ELF CLI with --original or --go, or the saved module with --wasm.")
    return {"source":"live inspection of supplied application artifacts", "artifacts":files,
            "scope":"ELF sections and direct dynamic dependencies are reported per file. An optional supplied installation tree counts regular files once per path and excludes symlinks. Archived revision labels describe the historical comparator. The caller supplies provenance for each current input."}


def upstream(_, args):
    ci = load(RESEARCH / "current-ci-metrics.json")
    original = next(iter(ci["artifacts"]["platform"]["members"].values()))
    names = ("startup", "disk_footprint", "memory", "allocs", "criterion_planner", "criterion_query_e2e")
    groups = {name:[{"profile":g["name"], "unit":g["unit"], "observations":g["rows"]}
                    for g in original["families"][name]["groups"]] for name in names}
    assert all(groups.values()) and all(g["unit"]=="s" for g in groups["startup"])
    assert all(g["unit"]=="B" for name in ("memory","disk_footprint") for g in groups[name])
    return {"source":"archived upstream native application observations", "run_id":ci["run_id"],
            "revision":original["commit"], "platform":original["target"], "groups":groups,
            "scope":"Startup is in-process database reopen time. RSS is per workload process. Disk footprint is the database directory. Criterion observations use their own planner or QueryRunner fixture. None is a matched Vive deployment."}
