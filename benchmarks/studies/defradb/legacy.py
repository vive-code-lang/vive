"""Preserve earlier DefraDB footprint, CRDT and linked test boundaries."""
from collections import Counter
import ctypes
import json
import os
from pathlib import Path
import platform
import random
import re
import runpy
import sys
import tempfile
from .common import ROOT, PORT, load, run, select_core


def linker(_,args):
    results=ROOT/"docs/vive/results"
    base=load(results/"defra-baseline-rust.json")["artifacts"][0]["elf"]
    folded=load(results/"defra-linker-control.json")
    families=load(results/"defra-retained-families.json")
    savings=base["file_bytes"]-folded["elf"]["file_bytes"]
    executable=base["executable_section_bytes"]-folded["elf"]["executable_section_bytes"]
    assert savings==folded["bytes_saved"] and executable==folded["executable_bytes_saved"]
    return {"source":"archived diagnostic-symbol analysis and actual default/ICF-safe release ELF observations",
            "revision":folded["commit"],"baseline_file_bytes":base["file_bytes"],
            "folded_file_bytes":folded["elf"]["file_bytes"],"file_bytes_saved":savings,
            "executable_section_bytes_saved":executable,"smoke_exit":folded["smoke_exit_code"],
            "observed_repeated_families":families["repeated_families"],
            "observed_repeated_family_code_bytes":families["repeated_family_code_bytes"],
            "observed_total_unique_symbol_bytes":families["total_unique_symbol_bytes"],
            "largest_recorded_families":families["largest_families"],"runtime_family_bytes":families["runtime_family_bytes"],
            "scope":"ELF differences are recomputed from the original product records. Family counts are the saved original diagnostic-symbol inventory. No current link or new diagnostic symbol attribution is claimed."}


def counter(out,args):
    compiler=runpy.run_path(str(ROOT/"experiments/compiler.py"))
    kernel=ROOT/"examples/defra/int64_counter.vive"
    unit=out/"counter.c"
    unit.write_text(compiler["emit"](compiler["compile_source"](kernel.read_text())))
    dylib=out/("counter.dylib" if platform.system()=="Darwin" else "counter.so")
    run(os.environ.get("CC","clang"),"-O3","-fPIC","-shared",unit,"-o",dylib)
    merge=ctypes.CDLL(str(dylib)).bl_fn_merge_int64_operand
    merge.argtypes=[ctypes.c_int64,ctypes.c_int64]
    merge.restype=ctypes.c_int64
    edges=[-(1<<63),-(1<<63)+1,-(1<<62),-2,-1,0,1,2,1<<62,(1<<63)-2,(1<<63)-1]
    rng=random.Random(192001)
    pairs=[(a,b) for a in edges for b in edges]
    pairs.extend((rng.randrange(-(1<<63),1<<63),rng.randrange(-(1<<63),1<<63)) for _ in range(2048))
    for a,b in pairs:
        assert merge(a,b)==((a+b+(1<<63))%(1<<64))-(1<<63)
    result=load(ROOT/"docs/vive/results/defra-counter.json")
    assert len(pairs)==result["go_oracle"]["cases"]
    ffi=load(ROOT/"docs/vive/results/defra-counter-ffi.json")
    names=re.findall(r"^test (\w+) \.\.\. ok$",ffi["test_output"],re.MULTILINE)
    if len(names)!=3 or ffi["test_exit_code"]!=0:raise ValueError("incomplete original stored-document fixture")
    live=[]
    if args.counter_test:
        for name in names:
            output=run(args.counter_test.resolve(),"--exact",name)
            if f"test {name} ... ok" not in output:raise ValueError(name)
            live.append(name)
    return {"source":"live numeric prototype scalar, saved historical profiles and optional pinned Rust stored-document product",
            "live_scalar_operand_pairs":len(pairs),"original_go_oracle_cases":result["go_oracle"]["cases"],
            "historical_profiles":[{"profile":p["profile"],"pairs_per_target":p["pairs_per_target"],
                "native_file_bytes":p["elf"]["file_bytes"],"wasm_file_bytes":p["wasm"]["bytes"]} for p in result["artifacts"]],
            "stored_document_revision":ffi["commit"],"stored_document_archive_bytes":ffi["archive_file_bytes"],
            "archived_stored_document_tests":names,"live_stored_document_tests":live,
            "scope":"The current host-native scalar is compared with full-range arithmetic. Native/Wasm profile sizes and Rust CRDT integration belong to the historical products. Supplying the saved Rust libtest product executes all three original StoredDocument fixtures."}


def vector(_,args):
    record=load(ROOT/"docs/vive/results/defradb-vector-suite.json")
    observed=Counter(row["status"] for row in record["cases"])
    for status,count in observed.items():assert count==record["counts"][status]
    selected=("ivfpq_engine::k_zero_returns_nothing","quantize_kmeans::an_empty_sample_fits_nothing")
    live=[]
    if args.vector_test:
        for name in selected:
            text=run(args.vector_test.resolve(),"--test-threads=1","--exact",name)
            if f"test {name} ... ok" not in text:raise ValueError(name)
            live.append(name)
    return {"source":"archived complete original Rust vector-suite outcomes and optional saved native test product",
            "revision":record["source_base"],"archived_process_elapsed_seconds":record["elapsed_seconds"],
            "counts":dict(observed),"ignored":[r["name"] for r in record["cases"] if r["status"]=="ignored"],
            "live_selected_tests":live,"scope":"The original elapsed seconds cover functional suite execution. The bounded saved-product option executes two exact non-ignored functional cases."}


def natural(out,args):
    product=args.rest_build
    if product is None and platform.system()=="Linux":
        product=out/"natural"
        if not product.exists():run(PORT/"natural_rest_server/build.sh",select_core(args),product)
    if args.patch_baselines:
        from .durable_patches import build_sync_go, compare
        if product is None:
            raise ValueError("supply --rest-build or build the service on Linux")
        go_source,rust=args.patch_baselines
        return compare(out,product,build_sync_go(go_source,out),rust,args.samples,args.calls)
    if product is None:
        historical=load(PORT/"bootstrap_typed_client/natural-history.json")
        return {"source":"archived natural-ID identity and physical block corpus","source_revisions":historical["sources"],
                "documents":len(historical["cases"]),"blocks":len(historical["blocks"]),"tombstones":len(historical["tombstones"]),
                "scope":"A live service replay requires a native saved --rest-build or Linux to compile the original journal adapter. The archive is a data corpus, not a fresh service process."}
    scripts=("example.py","directory_example.py","batch_example.py")
    results=[]
    with tempfile.TemporaryDirectory(dir=out) as temp:
        for name in scripts:
            rel="ports/defradb/natural_rest_server/"+name
            if args.rest_revision:
                import subprocess
                spec=f"{args.rest_revision}:{rel}"
                if name=="batch_example.py" and subprocess.run(["git","-C",ROOT,"cat-file","-e",spec],capture_output=True).returncode:continue
                script=Path(temp)/name
                script.write_text(run("git","-C",ROOT,"show",spec))
            else:
                script=ROOT/rel
            if name=="directory_example.py" and not args.go:continue
            argv=[sys.executable,"-B",script,product.resolve()]
            if name=="directory_example.py":argv.append(args.go.resolve())
            results.append({"fixture":name,"output":run(*argv).strip()})
    return {"source":"live original natural REST service and source-matched registered fixtures","fixtures":results,
            "service_revision":args.rest_revision or run("git","-C",ROOT,"rev-parse","HEAD").strip(),
            "scope":"The configured HTTP and available batch fixture use the real server and journal. The stock Go CLI directory/reopen fixture runs only with --go. Historical saved products use their own Git revision's scripts."}


def go_helpers(out,args):
    from .common import common_root
    original=ROOT/"docs/vive/research/defradb-2026-10-25/go-helper-probes"
    archived=load(original/"results.json")
    repo=args.go_repo or common_root()/".research-cache/defradb-go-20261025"
    if not repo.is_dir():
        if args.go_repo:raise SystemExit(f"Go source checkout is unavailable: {repo}")
        return {"source":"archived original pinned Go helper observations","record":archived,
                "scope":"Supply --go-repo with the original source commit and Go toolchain to execute the six public overlay observations."}
    revision=run("git","--git-dir",repo/".git","rev-parse","HEAD").strip()
    if revision!=archived["source_commit"]:raise ValueError("Go source revision differs from the helper probe")
    overlay=out/"go-overlay.json"
    overlay.write_text(json.dumps({"Replace":{str(repo/"internal/connor/defralens_helper_probe_test.go"):
                                              str(original/"helper_probe_test.go")}}))
    text=run(os.environ.get("GO","go"),"test","-mod=readonly","-vet=off","-p=4","-count=1","-v",
             "-run","^TestDefraLensGoHelperProbe$","-overlay="+str(overlay),"./internal/connor",
             cwd=repo,env=dict(os.environ,GOTOOLCHAIN="local",GOMAXPROCS="4"))
    rows=[json.loads(line[line.index("{"):]) for line in text.splitlines() if '{"case"' in line]
    if rows!=archived["cases"]:raise ValueError(("Go helper observations differ",rows))
    return {"source":"live original pinned Go connor helper tests using the historical read-only overlay",
            "revision":revision,"observations":rows,"scope":"Exact integer and mixed numeric comparisons, timestamp-shaped string equality and three universal-predicate inputs. The benchmark measures functional outcomes."}


def number_projection(out,args):
    import shutil
    from .common import common_root
    core=select_core(args)
    lean=os.environ.get("LEAN") or shutil.which("lean")
    if not lean:
        lean=next((common_root()/".research-cache/toolchains").glob("lean-4.19.0-*/bin/lean"))
    work=out/"projection"
    script=PORT/"bench/number_projection/check.py"
    launcher="import sys,runpy; from pathlib import Path; path=sys.argv.pop(1); sys.path.insert(0,str(Path(path).parent)); runpy.run_path(path,run_name='__main__')"
    text=run(sys.executable,"-I","-c",launcher,script,"--core",core,"--lean",lean,"--work",work)
    report=json.loads(text.strip().splitlines()[-1])
    return {"source":"live pinned serde_json::Number Rust oracle, ordinary Core reference and native exports",
            "observations":report,"rounding_probe":(work/"rounding.tsv").read_text().splitlines(),
            "scope":"The original conversion-bit and branch corpus is compared across the Rust caller, Core machine and nativeC. The rounding receipt retains the nondefault host rounding observation separately."}


def compiler_exports(out,args):
    import subprocess
    core=select_core(args)
    sources=[("valid_utf8",PORT/"bootstrap_typed_fields/utf8.vive")]
    if args.wide_genesis:sources.append(("store_wide_genesis",args.wide_genesis.resolve()))
    compilers=[("current",core/".lake/build/bin/nativeC")]
    if args.compiler_before:compilers.insert(0,("before",args.compiler_before.resolve()))
    rows=[]
    for label,binary in compilers:
        for proc,source in sources:
            symbol="vive_"+proc
            unit=out/(label+"-"+proc+".c")
            command=[binary,"export",source,proc,symbol]
            counts=out/(label+"-"+proc+".callgrind")
            if args.callgrind:
                command=["valgrind","--tool=callgrind","--callgrind-out-file="+str(counts),*command]
            with unit.open("w") as generated:
                subprocess.run(command,stdout=generated,check=True)
            obj=unit.with_suffix(".o")
            run(os.environ.get("CC","clang"),"-O3","-std=c11","-I",core/"runtime","-c",unit,"-o",obj)
            row={"compiler":label,"entry":proc,"emitted_c_bytes":unit.stat().st_size,"clang_object_bytes":obj.stat().st_size}
            if args.callgrind:row["compiler_guest_instructions"]=int(re.search(r"^summary: (\d+)",counts.read_text(),re.MULTILINE)[1])
            rows.append(row)
    return {"source":"live nativeC export and Clang O3 object construction","observations":rows,
            "scope":"The UTF-8 header is in the public port. The frozen wide-genesis source and prior issuer are supplied separately when available. Linux --callgrind counts the compiler process. This boundary excludes database execution and downstream Clang work from the instruction count."}
