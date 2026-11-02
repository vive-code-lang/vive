"""Replay the historical cloned-Doc backward cursor on the pinned Rust database."""
import json
import random
import runpy
import shutil
import statistics
import tempfile
import time
from pathlib import Path
from .common import PORT
from .products import original
from .storage import server, version

SIZE=2051
BOUNDARY=2049
FIELDS="_docID rank ordinal label payload tags"
# Tokens in the original saved empty and last-one HTTP requests.
ANCHORS={
    "SlowRows":("bae-5b2351a9-cb5d-5768-a330-dc171ebb6158","bae-9e0b66cb-b57c-533b-8e44-1f30299d1d84"),
    "FastRows":("bae-f4a2be17-5b2d-5334-bb08-999b2b6f1326","bae-bc5926ea-c024-5a79-9cb8-6b781f828d20"),
}
LIMITS=(("last-1",1),("last-64",64),("last-1024",1024),("unbounded",None),("empty",64),("last-0",0))


def rows(collection):
    values=[]
    for rank in range(SIZE):
        values.append({"rank":rank,"ordinal":rank,"label":f"{collection}-group-{rank%7}",
                       "payload":json.dumps({"id":rank,"text":"λ"+"x"*(129+rank%17),
                           "nested":[None,rank,{"collection":collection}]},separators=(",",":")),
                       "tags":[] if rank%5==0 else [collection,f"tag-{rank%11}","λ"]})
    random.Random(9220).shuffle(values)
    return values


def seed(binary,store,evidence,public):
    sequence={}
    schema=" ".join("type "+name+" { rank: Int ordinal: Int label: String payload: String tags: [String] }" for name in ANCHORS)
    with server(binary,store,evidence,public) as (_,connection,_):
        public["request"](connection,"collections",schema,text=True)
        for name in ANCHORS:
            intended=rows(name)
            inserted={}
            for i in range(0,SIZE,128):
                batch=intended[i:i+128]
                literals=["{"+",".join(k+":"+json.dumps(v) for k,v in row.items())+"}" for row in batch]
                mutation="mutation{add_"+name+"(input:["+",".join(literals)+"]){"+FIELDS+"}}"
                actual=public["query"](connection,mutation)[0]["add_"+name]
                if len(actual)!=len(batch):raise ValueError("incomplete stored batch")
                inserted.update({row["ordinal"]:row for row in actual})
            for row in intended:
                observed=inserted[row["ordinal"]]
                if {k:v for k,v in observed.items() if k!="_docID"}!=row:raise ValueError("stored payload differs")
            order=sorted(intended,key=lambda r:r["ordinal"]) if name=="FastRows" else intended
            sequence[name]=[inserted[row["ordinal"]] for row in order]
            if tuple(sequence[name][n]["_docID"] for n in (0,BOUNDARY))!=ANCHORS[name]:
                raise ValueError("stored token boundaries differ from the original application run")
        public["request"](connection,"index",{"name":"FastRows_rank","collection":"FastRows","fields":["rank"]})
    return sequence


def cases(sequences,token):
    for name,sequence in sequences.items():
        keyed=name=="FastRows"
        for label,last in LIMITS:
            boundary=0 if label=="empty" else BOUNDARY
            selected=sequence[:boundary]
            if last is not None:selected=selected[len(selected)-min(last,len(selected)):]
            args=["order:{rank:ASC}"] if keyed else []
            if last is not None:args.append(f"last:{last}")
            args.append("before:"+json.dumps(token(sequence[boundary],keyed)))
            query="{_cursor{"+name+"("+",".join(args)+"){"+FIELDS+"} _pageInfo{hasNext hasPrev startCursor endCursor}}}"
            page={"hasNext":True,"hasPrev":last is not None and boundary>last,
                  "startCursor":token(selected[0],keyed) if selected else None,
                  "endCursor":token(selected[-1],keyed) if selected else None}
            expected={"data":{"_cursor":{name:selected,"_pageInfo":page}}}
            yield name+"-"+label,json.dumps({"query":query},separators=(",",":")).encode(),expected,len(selected)


def exchange(connection,payload,expected):
    start=time.perf_counter_ns()
    connection.request("POST","/api/v0/graphql",payload,{"Content-Type":"application/json"})
    response=connection.getresponse()
    body=response.read()
    elapsed=time.perf_counter_ns()-start
    if response.status!=200 or json.loads(body)!=expected:raise ValueError("stored FIFO response differs from the original rows or cursor flags")
    return elapsed


def study(out,args):
    baseline=original(out,args)
    info=version(baseline)
    arms=[("rust",baseline)]
    for arm,product in (("raw",args.fifo_raw),("typed",args.fifo_typed),("window",args.fifo_window)):
        if product:version(product);arms.append((arm,product.resolve()))
    public=runpy.run_path(str(PORT/"bench/query_policy/public.py"))
    samples=min(args.samples,3)
    calls=1 if args.check_only else min(args.calls,12)
    observations=[]
    with tempfile.TemporaryDirectory(dir=out,prefix="fifo-") as temp:
        scratch=Path(temp)
        store=scratch/"seed"
        store.mkdir()
        sequences=seed(baseline,store,out/"seed",public)
        for name,payload,expected,count in cases(sequences,public["token"]):
            for block in range(samples):
                ordered=arms[block%len(arms):]+arms[:block%len(arms)]
                for arm,binary in ordered:
                    clone=scratch/"work"
                    shutil.copytree(store,clone)
                    with server(binary,clone,out/f"{name}-{arm}-{block}",public) as (_,conn,_):
                        for _ in range(3):exchange(conn,payload,expected)
                        measured=[exchange(conn,payload,expected) for _ in range(calls)]
                    shutil.rmtree(clone)
                    observations.append({"case":name,"arm":arm,"block":block,"verified_response_rows":count,
                        "warm_requests":3,"elapsed_ns":measured,"median_ns_per_request":statistics.median(measured)})
    return {"source":"live full public Rust76 backward cursor on the original SlowRows and FastRows corpus","cli":info,
            "rows_per_collection":SIZE,"boundary":BOUNDARY,"observations":observations,
            "scope":"The original unindexed slow path deep-clones actual Rust Doc values into a bounded FIFO. The rank-index fast path is a dispatch control. Each fresh server gets a clone of the closed store, three warm requests and up to twelve measured calls. Time spans HTTP send through complete body read. All returned rows and tokens are checked after the clock. The default uses the stock Rust release; supplied source-matched raw, typed or window products add their own observed arms."}


def component(out,args):
    import os
    import platform
    from .common import PIN, ROOT, run, rust_repo
    revision="9fce11ce46"
    base="core/bench/deque-window/component"
    def archived(name):return run("git","-C",ROOT,"show",f"{revision}:{base}/{name}")
    oracle=out/"measure.py"
    oracle.write_text(archived("measure.py"))
    digest=runpy.run_path(str(oracle))["digest"]
    if args.fifo_component:
        exe=args.fifo_component.resolve()
        arms=("rust","cpp","composed","window")
    else:
        source=out/"src"
        source.mkdir(exist_ok=True)
        (source/"doc.rs").write_text(run("git","-C",rust_repo(args),"show",f"{PIN}:crates/query/src/doc.rs"))
        (out/"Cargo.toml").write_text(archived("Cargo.toml"))
        (out/"Cargo.lock").write_text(archived("Cargo.lock"))
        (out/"control.cpp").write_text(archived("control.cpp"))
        original=archived("main.rs")
        imports=original[original.index("use doc::Doc;"):original.index("fn success<")].replace("use native::{Call, DocQueue};\n","")
        main=original[original.index("fn main() {"):].replace(
            '        "composed" => vive_window::<false>,\n        "window" => vive_window::<true>,\n',"")
        main=main.replace("    assert!(width > 0);","    assert!(width > 0);\n    assert_eq!((std::mem::size_of::<Doc>(),std::mem::align_of::<Doc>()),(64,8));")
        drop='''#[no_mangle]
pub unsafe extern "C" fn vive_rust_drop_doc(value: *mut c_void) {
    std::ptr::drop_in_place(value.cast::<Doc>());
}
'''
        (source/"main.rs").write_text("mod doc;\n"+imports+drop+main)
        run(os.environ.get("CXX","clang++"),"-O3","-std=c++20","-c",out/"control.cpp","-o",out/"control.o")
        run("ar","rcs",out/"libwindowcpp.a",out/"control.o")
        cxxlib="c++" if platform.system()=="Darwin" else "stdc++"
        flags=f"-C panic=abort -L native={out} -l static=windowcpp -l dylib={cxxlib}"
        run("cargo","build","--locked","--release","--manifest-path",out/"Cargo.toml","--target-dir",out/"target",
            env=dict(os.environ,RUSTFLAGS=flags),cwd=out)
        exe=out/"target/release/cursor-window-component"
        arms=("rust","cpp")
    n=4096
    repeats=1 if args.check_only else min(args.calls,32)
    records=[]
    for width in (1,2,65,1025):
        for arm in arms:
            for count in (0,1,width-1,width,width+1):
                _,value=map(int,run(exe,arm,str(count),str(width),"1").split())
                if value!=digest(count,width):raise ValueError((arm,count,width))
        for block in range(args.samples):
            for arm in arms[block%len(arms):]+arms[:block%len(arms)]:
                elapsed,value=map(int,run(exe,arm,str(n),str(width),str(repeats)).split())
                expected=(repeats*digest(n,width))&((1<<64)-1)
                if value!=expected:raise ValueError((arm,n,width))
                records.append({"arm":arm,"block":block,"width":width,"source_docs":n,"scans":repeats,"elapsed_ns":elapsed,"digest":value})
    return {"source":"live historical cloned-Doc component on pinned Rust Doc and original queue controls",
            "rust_revision":PIN,"vive_revision":revision,"observations":records,
            "scope":"Rows use the exact upstream Rust Doc containing nested serde_json values. The original component deep-clones each row, drops the oldest after overflow, discards the extra row, drains and observes the retained values. Rust VecDeque and C++ deque are built by default. A saved complete historical component adds both generated Vive arms. This clock excludes the database, GraphQL and network."}
