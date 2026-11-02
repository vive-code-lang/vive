"""Replay the historical cloned-Doc backward cursor on the pinned Rust database."""
import gzip
import json
import os
import random
import runpy
import shutil
import statistics
import tempfile
import time
from functools import partial
from pathlib import Path
from .common import HERE, PIN, PORT, run, rust_repo
from .products import original
from .storage import server, version

SIZE=2051
BOUNDARY=2049
FIELDS="_docID rank ordinal label payload tags"
ORDERS=((0,1,3,2),(1,2,0,3),(2,3,1,0),(3,0,2,1))


def order(full,active,block):
    return [full[i] for i in ORDERS[block%4] if full[i] in active]
# Tokens in the original saved empty and last-one HTTP requests.
ANCHORS={
    "SlowRows":("bae-5b2351a9-cb5d-5768-a330-dc171ebb6158","bae-9e0b66cb-b57c-533b-8e44-1f30299d1d84"),
    "FastRows":("bae-f4a2be17-5b2d-5334-bb08-999b2b6f1326","bae-bc5926ea-c024-5a79-9cb8-6b781f828d20"),
}


def rows(collection):
    values=[]
    for rank in range(SIZE):
        values.append({"rank":rank,"ordinal":rank,"label":f"{collection}-group-{rank%7}",
                       "payload":json.dumps({"id":rank,"text":"λ"+"x"*(129+rank%17),
                           "nested":[None,rank,{"collection":collection}]},separators=(",",":")),
                       "tags":[] if rank%5==0 else [collection,f"tag-{rank%11}","λ"]})
    random.Random(9220).shuffle(values)
    return values


def seed(binary,store,evidence,public,launch):
    schema=" ".join("type "+name+" { rank: Int ordinal: Int label: String payload: String tags: [String] }" for name in ANCHORS)
    with launch(binary,store,evidence) as session:
        connection=session[1]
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
            if tuple(inserted[order[n]["ordinal"]]["_docID"] for n in (0,BOUNDARY))!=ANCHORS[name]:
                raise ValueError("stored token boundaries differ from the original application run")
        public["request"](connection,"index",{"name":"FastRows_rank","collection":"FastRows","fields":["rank"]})


def cases():
    with gzip.open(HERE/"fifo_source/application-oracles.json.gz","rt") as original:
        for record in json.load(original):
            name=record["case"]
            collection=name.partition("-")[0]
            expected=record["body"]
            yield name,record["request_utf8"].encode(),expected,len(expected["data"]["_cursor"][collection])


def exchange(connection,payload,expected):
    start=time.perf_counter_ns()
    connection.request("POST","/api/v0/graphql",payload,{"Content-Type":"application/json"})
    response=connection.getresponse()
    body=response.read()
    elapsed=time.perf_counter_ns()-start
    if response.status!=200 or json.loads(body)!=expected:raise ValueError("stored FIFO response differs from the original rows or cursor flags")
    return elapsed


def study(out,args):
    if args.fifo_products:
        arms=[(name,(args.fifo_products/name/"defra").resolve()) for name in ("rust","raw","typed","window")]
    else:
        arms=[("rust",original(out,args))]
        arms.extend((arm,product.resolve()) for arm,product in
                    (("raw",args.fifo_raw),("typed",args.fifo_typed),("window",args.fifo_window)) if product)
    versions={arm:version(product) for arm,product in arms}
    baseline=arms[0][1]
    public=runpy.run_path(str(PORT/"bench/query_policy/public.py"))
    launch=partial(server,public=public) if args.fifo_server_cpu is None else partial(
        public["server"],timeout=30,server_cpus=[args.fifo_server_cpu])
    samples=min(args.samples,12)
    calls=1 if args.check_only else min(args.calls,12)
    observations=[]
    with tempfile.TemporaryDirectory(dir=out,prefix="fifo-") as temp:
        scratch=Path(temp)
        store=scratch/"seed"
        store.mkdir()
        seed(baseline,store,out/"seed",public,launch)
        inputs=list(cases())
        binaries=dict(arms)
        for block in range(samples):
            rotated=inputs[block:]+inputs[:block]
            for position,(name,payload,expected,count) in enumerate(rotated):
                for arm_position,arm in enumerate(order(("rust","raw","typed","window"),binaries,block)):
                    binary=binaries[arm]
                    clone=scratch/"work"
                    shutil.copytree(store,clone)
                    with launch(binary,clone,out/f"{name}-{arm}-{block}") as session:
                        conn=session[1]
                        for _ in range(3):exchange(conn,payload,expected)
                        measured=[exchange(conn,payload,expected) for _ in range(calls)]
                    shutil.rmtree(clone)
                    observations.append({"case":name,"arm":arm,"block":block,"case_position":position,"arm_position":arm_position,"verified_response_rows":count,
                        "warm_requests":3,"elapsed_ns":measured,"median_ns_per_request":statistics.median(measured)})
    paired=[]
    for name in dict.fromkeys(row["case"] for row in observations):
        medians={arm:{row["block"]:row["median_ns_per_request"] for row in observations if row["case"]==name and row["arm"]==arm}
                 for arm,_ in arms}
        for index,(arm,_) in enumerate(arms):
            for reference,_ in arms[:index]:
                ratios=[value/medians[reference][block] for block,value in medians[arm].items()]
                q1,_,q3=statistics.quantiles(ratios,n=4,method="inclusive") if len(ratios)>1 else ratios*3
                paired.append({"case":name,"contrast":arm+"/"+reference,"block_ratios":ratios,
                               "q25":q1,"median":statistics.median(ratios),"q75":q3})
    return {"source":"live full public Rust76 backward cursor on the original SlowRows and FastRows corpus","versions":versions,"paired":paired,
            "rows_per_collection":SIZE,"boundary":BOUNDARY,"observations":observations,
            "client_cpu_mask":sorted(os.sched_getaffinity(0)) if hasattr(os,"sched_getaffinity") else None,"server_cpu":args.fifo_server_cpu,
            "scope":"The original unindexed slow path deep-clones actual Rust Doc values into a bounded FIFO. The rank-index fast path is a dispatch control. Each fresh server gets a clone of the closed store, three warm requests and up to twelve measured calls. Time spans HTTP send through complete body read. Each request uses the original recorded HTTP payload. All rows, flags and tokens are checked against its saved full response after the clock. The stock release runs alone by default. The matched product directory adds raw checked-frame, typed and fused-window releases built from the same Rust revision."}


def component(out,args):
    import platform
    inputs=HERE/"fifo_source/component"
    digest=runpy.run_path(str(inputs/"measure.py"))["digest"]
    if args.fifo_products or args.fifo_component:
        exe=(args.fifo_products/"cursor-window-component" if args.fifo_products else args.fifo_component).resolve()
        arms=("rust","cpp","composed","window")
    elif args.fifo_controls:
        exe=args.fifo_controls.resolve()
        arms=("rust","cpp")
    else:
        source=out/"src"
        source.mkdir(exist_ok=True)
        (source/"doc.rs").write_text(run("git","-C",rust_repo(args),"show",f"{PIN}:crates/query/src/doc.rs"))
        for name in ("Cargo.toml","Cargo.lock","control.cpp"):
            shutil.copyfile(inputs/name,out/name)
        original=(inputs/"main.rs").read_text()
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
            for arm in order(("rust","cpp","composed","window"),arms,block):
                elapsed,value=map(int,run(exe,arm,str(n),str(width),str(repeats)).split())
                expected=(repeats*digest(n,width))&((1<<64)-1)
                if value!=expected:raise ValueError((arm,n,width))
                records.append({"arm":arm,"block":block,"width":width,"source_docs":n,"scans":repeats,"elapsed_ns":elapsed,"ns_per_scan":elapsed/repeats,"digest":value})
    profiles=[]
    if args.callgrind:
        for arm in arms:
            fn={"cpp":"cpp_window","rust":"*cursor_window_component*rust_window*"}.get(arm,"*cursor_window_component*vive_window*")
            target=out/(arm+".callgrind")
            output=run("valgrind","--tool=callgrind","--collect-atstart=no","--toggle-collect="+fn,
                       "--cache-sim=no","--branch-sim=no","--callgrind-out-file="+str(target),exe,arm,"4096","65","1")
            if int(output.split()[1])!=digest(4096,65):raise ValueError((arm,"profile"))
            instructions=next(int(line.split()[1]) for line in target.read_text().splitlines() if line.startswith("summary:"))
            if not instructions:raise ValueError((arm,"empty scan profile"))
            profiles.append({"arm":arm,"source_docs":4096,"width":65,"guest_instructions":instructions,"toggle":fn})
    return {"source":"live historical cloned-Doc component on pinned Rust Doc and original queue controls",
            "rust_revision":PIN,"vive_revision":"9fce11ce46","observations":records,"width65_callgrind":profiles,
            "scope":"Rows use the exact upstream Rust Doc containing nested serde_json values. The original component deep-clones each row, drops the oldest after overflow, discards the extra row, drains and observes the retained values. Rust VecDeque and C++ deque are built by default. The rebuilt product directory or a saved component adds both generated Vive arms. Optional Linux Callgrind toggles on the scan function and measures one 4,096-document scan at width 65. This clock excludes the database, GraphQL and network."}
