"""Replay public Rust planner and checked Vive ranking implementations on bounded real fixtures."""
import csv
import json
import os
import platform
import runpy
import shutil
import sys
from pathlib import Path
from .common import HERE, ROOT, RESEARCH, PIN, export, library, load, run, rust_repo, select_core

CONDITIONS="crates/query/src/planner/index_selection/conditions.rs"


from benchmarks.toolchain_sources import rust_interface


def corpus_rows():
    oracle=runpy.run_path(str(RESEARCH/"ordering-oracle/check.py"))
    for i,(order,index) in enumerate(oracle["cases"]()):
        if i%997==0 or len(order)>3:
            yield order,index,oracle["expected"](order,index)


def ordering(out,args):
    core=select_core(args)
    source=ROOT/"core/bench/defradb-ordering"
    unit=export(core,source/"ordering.vive","can_be_ordered_by_index","vive_ordering",out)
    lib=out/("ordering.dylib" if platform.system()=="Darwin" else "ordering.so")
    library(core,[unit],lib)
    corpus=out/"cases.jsonl"
    with corpus.open("w") as f:
        for order,index,expected in corpus_rows():
            f.write(json.dumps({"order":order,"index":index,"expected":expected})+"\n")
    report=out/"ordering.json"
    run(sys.executable,source/"check.py","--rust-repo",rust_repo(args),"--corpus",corpus,
        "--library",lib,"--output",report,"--repeats",str(args.samples),"--iterations",str(args.calls))
    result=load(report)
    if not result["timings"]: raise ValueError("original ordering harness produced no observations")
    return {"source":"live original Rust comparison harness and checked Vive owner export", "rust_revision":PIN,
            "corpus_rows":result["cases"],"conformance_ns":result["conformance_ns"],
            "rust_harness_build_ns":result["rust_reference_build_ns"],"observations":result["timings"],
            "scope":"The five original arms separate direct original Rust, packed Rust, packed Vive, fresh Rust name interning alone and packing plus Vive. Node execution and storage access are outside these times."}


def clock(out,args):
    cc=os.environ.get("CC","clang")
    dest=out/"clock.o"
    run(cc,"-std=c11","-O2",*(["-DDEFRA_CALLGRIND"] if args.callgrind else []),
        "-c",HERE/"clock_support.c","-o",dest)
    return dest


def observations(exe,mode,args,directory):
    rows=[]
    for _ in range(args.samples):
        vals=list(map(int,run(exe,mode,str(args.calls)).split()))
        row={"wall_ns_per_call":vals[0]/args.calls,"process_cpu_ns_per_call":vals[1]/args.calls,"checksum":vals[2]}
        if len(vals)>3:
            row.update(allocation_calls_per_call=vals[3]/args.calls,requested_heap_bytes_per_call=vals[4]/args.calls)
        rows.append(row)
    result={"calls_per_sample":args.calls,"samples":rows}
    if args.callgrind:
        profile=directory/("callgrind-"+mode)
        run("valgrind","--tool=callgrind","--collect-atstart=no","--callgrind-out-file="+str(profile),
            exe,mode,str(args.calls))
        summary=next(line for line in profile.read_text().splitlines() if line.startswith("summary:"))
        result["guest_instructions_per_call"]=int(summary.split()[1])/args.calls
    return result


def rank_state(out,args):
    core=select_core(args)
    support=clock(out,args)
    cc=os.environ.get("CC","clang")
    rows={}
    for label,revision in [("scalar-results","84e91b3a5"),("borrowed-state","b5bd0cda2")]:
        d=out/label;d.mkdir(exist_ok=True)
        source=run("git","-C",ROOT,"show",revision+":ports/defradb/index_ranker/rank.vive")
        if "import storage" not in (core/"std/bit_reader_le.vive").read_text().splitlines():
            source=source.replace("import storage\n","",1)
        entry=d/"rank.vive";entry.write_text(source)
        (d/"binding.rs").write_text(run("git","-C",ROOT,"show",revision+":ports/defradb/index_ranker/binding.rs"))
        shutil.copyfile(HERE/"rank_probe.rs",d/"probe.rs")
        objects=[]
        for proc in ("rank_step","rank_finish"):
            c=export(core,entry,proc,"vive_"+proc,d);obj=d/(proc+".o")
            run(cc,"-O3","-std=c11","-I",core/"runtime","-c",c,"-o",obj);objects.append(obj)
        run("ar","rcs",d/"libvive_query.a",*objects)
        exe=d/"probe"
        run(os.environ.get("RUSTC","rustc"),"--edition=2021","-Copt-level=3",d/"probe.rs",
            "-L","native="+str(d),"-Clink-arg="+str(support),"-o",exe)
        rows[label]={"source_revision":revision,"two_observations_then_finish":observations(exe,"whole",args,d),
                     "finish_prepared_state":observations(exe,"finish",args,d)}
    return {"source":"live preserved checked entries and unchanged Rust bindings", "arms":rows,
            "scope":"Four pre-scored streams exercise missing counts, minimum count and first ties. The finish-only clock consumes prepared states. Neither clock includes filter parsing, index construction or database queries. Historical full-selector instruction totals use a broader region."}


def prefix(out,args):
    upstream=run("git","-C",rust_repo(args),"show",PIN+":"+CONDITIONS)
    start=upstream.index("pub fn can_be_ordered_by_index(")
    end=upstream.index("/// Select the best index for a filter",start)
    (out/"original.rs").write_text(upstream[start:end])
    revision="c8b4bd69f"
    patch=run("git","-C",ROOT,"show",revision+":ports/defradb/index_order_prefix/upstream.patch")
    # The unchanged closing brace of order_prefix is context in its original unified diff.
    section=patch[patch.index("+pub(crate) fn order_prefix("):]
    section=section[:section.index("\n /// Select the best index for a filter")]
    lines=[line[1:] for line in section.splitlines() if line.startswith(("+"," "))]
    (out/"streamed.rs").write_text("\n".join(lines)+"\n")
    shutil.copyfile(HERE/"prefix_probe.rs",out/"probe.rs")
    support=clock(out,args);exe=out/"prefix"
    run(os.environ.get("RUSTC","rustc"),"--edition=2021","-Copt-level=3",out/"probe.rs",
        "-Clink-arg="+str(support),"-o",exe)
    rows={label:observations(exe,label,args,out) for label in ("original","streamed")}
    return {"source":"live pinned original prefix helper and registered streaming patch", "rust_revision":PIN,
            "patch_revision":revision, "arms":rows,
            "scope":"The three orders are the registered filtered_prefix_counts_fixed_terms_after_raw_fallback_fails cases. Both algorithms borrow the same prepared equality condition. CPU, wall time and allocation counts cover only prefix selection. JSON/filter parsing, candidate ranking, plan construction and storage remain outside these clocks."}


def direct_host(out,args):
    core=select_core(args)
    source=ROOT/"core/bench/defradb-ordering"
    harness=runpy.run_path(str(source/"host_check.py"))
    exe=out/"direct"
    harness["build_host"](core,rust_repo(args),exe,os.environ.get("RUSTC","rustc"))
    methods=harness["METHODS"]
    cases=[]
    for order,index,(usable,reverse) in corpus_rows():
        fields=[str(1+int(reverse) if usable else 0),str(len(order)),str(len(index))]
        for path,desc in order:fields.extend([str(len(path)),str(int(desc)),*("x"+name.encode().hex() for name in path)])
        for name,desc in index:fields.extend([str(int(desc)),"x"+name.encode().hex()])
        cases.append(" ".join(fields))
    checked=run(exe,"check",input="\n".join(cases)+"\n").strip()
    observations=[]
    for n,kind,method,repeat,elapsed in csv.reader(run(exe,"bench",str(args.samples),str(args.calls)).splitlines()):
        observations.append({"fields":int(n),"shape":kind,"arm":methods[int(method)],
                             "repeat":int(repeat),"calls":args.calls,"elapsed_ns":int(elapsed)})
    assert len(observations)==27*len(methods)*args.samples
    return {"source":"live native C worker with typed Rust bindings and original Rust caller harness",
            "rust_revision":PIN,"checks":checked,"observations":observations,
            "scope":"Borrowed original names, schema-qualified short text, prepared field keys, and query binding plus comparison are distinct arms. Index binding and complete planning are outside the timed calls."}


def compact(out,args):
    source=ROOT/"core/bench/defradb-ordering"
    canonical=runpy.run_path(str(source/"rust_export_bench.py"))
    pinned=run("git","-C",rust_repo(args),"show",f"{PIN}:{CONDITIONS}")
    helper=pinned[pinned.index("pub fn can_be_ordered_by_index("):pinned.index("/// Equality-fixed scalar fields")]
    harness=(source/"borrowed_harness.rs").read_text().split("fn main() {")[0].replace("__RUST_HELPER__",helper)
    core=select_core(args)
    program_text=(source/"compact.vive").read_text()
    original_header=next(line for line in program_text.splitlines() if line.startswith("proc ordering_compact "))
    scratch=original_header.split("result ",1)[1].split(" ok ",1)[0].split()
    # The original signature named private temporaries as initially dead formals.
    # Current Rust exports need a distinct result slot and private locals.
    header="proc ordering_compact in data:owner result?:word ok data result err data result\n  locals "+" ".join(name+":word" for name in scratch)
    input_source=out/"compact.vive"
    input_source.write_text(program_text.replace(original_header,header))
    exporter, _, link = rust_interface(core)
    generated=run(exporter,"export",input_source,"ordering_compact")
    main=canonical["MAIN"].replace("0..7",f"0..{args.samples}").replace("sample(2000000,",f"sample({args.calls},")
    exe=out/"compact"
    program=out/"compact.rs"
    program.write_text(harness+generated+main)
    run(os.environ.get("RUSTC","rustc"),*link,"--edition=2021","-Awarnings","-Copt-level=3","-Ccodegen-units=1",program,"-o",exe)
    rows=[]
    for n,kind,method,repeat,ns in csv.reader(run(exe).splitlines()):
        rows.append({"fields":int(n),"shape":kind,"arm":["rust-original","rust-compact","vive-rust-module"][int(method)],
                     "repeat":int(repeat),"calls":args.calls,"elapsed_ns":int(ns)})
    return {"source":"fresh generated compact Rust module and original prepared-word benchmark", "rust_revision":PIN,
            "observations":rows,"scope":"Three original arms over 24 shapes. Schema/order tokenization runs outside each sample."}


def linked(out,args):
    integration=ROOT/"core/bench/defradb-ordering/integration"
    archived=load(integration/"direct/correctness.json")
    allocation=load(integration/"direct/allocation.json")
    assert archived["query_tests_failed"]==0 and allocation["repeated_window"]["correct"]
    reports=[]
    if args.query_driver or args.query_candidate:
        corpus=out/"queries.jsonl"
        with corpus.open("w") as f:
            for i,(order,index,expected) in enumerate(corpus_rows()):
                f.write(json.dumps({"id":i,"order":order,"index":index,"expected":expected})+"\n")
        for arm,driver in [("rust",args.query_driver),("vive",args.query_candidate)]:
            if not driver:continue
            path=out/(arm+"-linked.json")
            run(sys.executable,integration/"check_real_query.py","--driver",driver.resolve(),"--cases",corpus,
                "--report",path,"--implementation",arm)
            reports.append(load(path))
    return {"source":"archived original linked query-crate validation, plus any supplied live linked products",
            "rust_revision":PIN,"original_linked_checks":archived,"original_public_allocation":allocation,
            "supplied_product_checks":reports,
            "scope":"The archived full query suite and allocation counter observed the linked public helper. Supplying the saved query JSONL drivers executes 260 independent original-string cases through each supplied linked crate."}

def order_plans(out, args):
    """Measure public planning across many candidate indexes, including first use."""
    if not args.plan_drivers:
        raise ValueError("provide the two release planner examples with --plan-drivers BEFORE AFTER")
    arms = list(zip(("before", "after"), map(Path.resolve, args.plan_drivers)))
    rows, allocations = [], []
    for width, indexes, winner in ((2, 1, 0), (16, 1, 0), (16, 4, 3), (16, 32, 0),
                                    (16, 32, 31), (8, 0, 0), (8, 12, 6)):
        for state in ("warm", "cold", "pair"):
            inputs = (str(width), str(indexes), str(winner), state, str(args.calls))
            if args.plan_allocation_drivers:
                for (name, _), driver in zip(arms, args.plan_allocation_drivers):
                    count, size = map(int, run(driver.resolve(), *inputs).split())
                    allocations.append(dict(fields=width, indexes=indexes, winner=winner, state=state,
                                            arm=name, calls=args.calls, allocations=count, bytes=size))
            for repeat in range(args.samples):
                for name, driver in (arms if repeat % 2 == 0 else reversed(arms)):
                    ns = run(driver, *inputs)
                    rows.append(dict(fields=width, indexes=indexes, winner=winner, state=state,
                                     repeat=repeat, arm=name, calls=args.calls, elapsed_ns=int(ns)))
    return {"observations": rows, "allocation_observations": allocations,
            "scope": "Warm reuses a planner after two untimed requests. Cold and pair include schema "
                     "cloning, construction, and one or two plans per measured iteration."}

