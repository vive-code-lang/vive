#!/usr/bin/env python3
"""Bounded original DefraDB studies with separate artifact, compiler, native and application metrics."""
import argparse
import json
import os
from pathlib import Path
import platform
import tempfile
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[3]))
from benchmarks.studies.defradb.common import ROOT, run
from benchmarks.studies.defradb import artifacts, document, planner, storage, history, traversal, legacy, fifo, ordering_observers, ordering_workspace

STUDIES = {
    "ordering-plans":planner.order_plans,
    "workspace-ordering":ordering_workspace.study,
    "direct-host-observers":ordering_observers.study,
    "go-helpers":legacy.go_helpers, "number-projection":legacy.number_projection, "compiler-exports":legacy.compiler_exports,
    "doc-fifo-query":fifo.study, "doc-fifo-component":fifo.component,
    "linker-footprint":legacy.linker, "counter-operand":legacy.counter, "vector-suite":legacy.vector, "natural-rest":legacy.natural,
    "public-graphql":storage.public_graphql,
    "kmeans-assign":traversal.assignment, "scoped-word-update":traversal.words,
    "compact-ordering":planner.compact, "linked-query":planner.linked,
    "planner-matrix":history.plans, "node-policy":history.node,
    "archived-artifacts":artifacts.archived, "live-artifacts":artifacts.live, "archived-upstream":artifacts.upstream,
    "document-blocks":document.blocks, "direct-host":planner.direct_host, "foreign-ordering":planner.ordering, "rank-state":planner.rank_state,
    "filtered-prefix":planner.prefix, "stored-reopen":storage.reopen, "stored-requests":storage.stored_requests, "index-materialization":storage.index_materialization, "server-startup":storage.startup,
}
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("study", choices=STUDIES)
    p.add_argument("--core",type=Path,default=os.environ.get("VIVE_CORE"))
    p.add_argument("--rust-repo",type=Path,default=os.environ.get("DEFRA_RUST_REPO"))
    p.add_argument("--fetch-products",action="store_true",help="download the saved exact public default-release Rust CLI when --original is absent")
    p.add_argument("--product-cache",type=Path,default=os.environ.get("DEFRA_PRODUCT_CACHE"),help="reuse downloaded official products between studies")
    p.add_argument("--original",type=Path,default=os.environ.get("DEFRA_ORIGINAL"),help="saved pinned Rust CLI")
    p.add_argument("--candidate",type=Path,default=os.environ.get("DEFRA_CANDIDATE"),help="saved source-matched substituted Rust CLI")
    p.add_argument("--go",type=Path,default=os.environ.get("DEFRA_GO"),help="saved pinned Go ELF CLI")
    p.add_argument("--install-root",type=Path,help="inspect regular files in a supplied complete installation tree")
    p.add_argument("--wasm",type=Path,default=os.environ.get("DEFRA_WASM"),help="saved application Wasm module")
    p.add_argument("--callgrind",action="store_true",help="measure marked planner helpers or cloned-Doc scan guest instructions using Linux Valgrind")
    p.add_argument("--ordering-products",type=Path,default=os.environ.get("DEFRA_ORDERING_PRODUCTS"),
                   help="rerun allocation, verification and object-symbol measurements from a saved direct-host-observers build")
    p.add_argument("--ordering-emission",type=Path,help="reuse the generated module and issuer receipt from an earlier direct-host-observers artifact directory")
    p.add_argument("--ordering-target",type=Path,default=os.environ.get("CARGO_TARGET_DIR"),help="reusable Cargo target for the real ordering query crate")
    p.add_argument("--go-repo",type=Path,help="source checkout at the historical Go helper revision")
    p.add_argument("--wide-genesis",type=Path,help="saved frozen store_wide_genesis Core input")
    p.add_argument("--compiler-before",type=Path,help="saved earlier nativeC executable for export costs")
    p.add_argument("--fifo-server-cpu",type=int,help="pin each FIFO database process to this Linux CPU using the original public server launcher")
    p.add_argument("--fifo-products",type=Path,default=os.environ.get("DEFRA_FIFO_PRODUCTS"),help="products directory from fifo_build.py all")
    p.add_argument("--fifo-controls",type=Path,default=os.environ.get("DEFRA_FIFO_CONTROLS"),
                   help="saved Rust/C++ cursor-window-component from this study's default source build")
    p.add_argument("--fifo-component",type=Path,help="saved four-arm cloned-Doc window component executable")
    p.add_argument("--fifo-raw",type=Path,help="saved raw owned-Doc queue release")
    p.add_argument("--fifo-typed",type=Path,help="saved typed owned-Doc queue release")
    p.add_argument("--fifo-window",type=Path,help="saved fused bounded-Doc queue release")
    p.add_argument("--counter-test",type=Path,help="saved pinned StoredDocument Rust libtest executable")
    p.add_argument("--vector-test",type=Path,help="saved original Rust vector-suite libtest executable")
    p.add_argument("--patch-baselines",nargs=2,type=Path,metavar=("GO_CHECKOUT","RUST_NODE"),
                   help="compare durable natural REST patches against sync-on-commit Go and Rust nodes")
    p.add_argument("--plan-drivers", type=Path, nargs=2, metavar=("BEFORE", "AFTER"),
                   help="release query examples built with plan_ordering.rs")
    p.add_argument("--plan-allocation-drivers", type=Path, nargs=2, metavar=("BEFORE", "AFTER"),
                   help="separate allocation counters built with plan_ordering_alloc.rs")
    p.add_argument("--workspace-go", action="store_true", help="include the native Go copied-order control")
    p.add_argument("--rest-build",type=Path,help="saved natural REST product directory with natural-rest-server and client/typed-client")
    p.add_argument("--rest-revision",help="Vive Git revision of a saved natural REST product and its fixtures")
    p.add_argument("--query-driver",type=Path,help="saved original linked Rust query JSONL driver")
    p.add_argument("--query-candidate",type=Path,help="saved substituted linked Rust query JSONL driver")
    p.add_argument("--planner-products",type=Path,default=os.environ.get("DEFRA_PLANNER_PRODUCTS"),help="directory with the three original release planner products and builds.json")
    p.add_argument("--node-manifest",type=Path,default=os.environ.get("DEFRA_NODE_MANIFEST"),help="original three-arm run.py binaries.json for node and audit products")
    p.add_argument("--phase",choices=("warm","first"),default="warm",help="planner-matrix timing boundary")
    p.add_argument("--cpu",type=int,help="Linux CPU for original node/planner products")
    p.add_argument("--samples",type=int,default=3)
    p.add_argument("--calls",type=int,default=256)
    p.add_argument("--check-only",action="store_true")
    p.add_argument("--artifacts",type=Path,help="retain generated files and JSON in this directory")
    args=p.parse_args()
    if args.check_only: args.samples,args.calls=1,8
    if min(args.samples,args.calls)<1:p.error("--samples and --calls must be positive")
    with tempfile.TemporaryDirectory(prefix="vive-defradb-study-") as tmp:
        out=args.artifacts.resolve() if args.artifacts else Path(tmp)
        out.mkdir(parents=True,exist_ok=True)
        result=STUDIES[args.study](out,args)
        report={"study":args.study,"host":platform.platform(),"suite_revision":run("git","-C",ROOT,"rev-parse","HEAD").strip(),
                "check_only":args.check_only,"result":result}
        text=json.dumps(report,indent=2)
        if args.artifacts:(out/"report.json").write_text(text+"\n")
        print(text)
if __name__=="__main__":
    main()
