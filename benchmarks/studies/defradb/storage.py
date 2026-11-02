"""Reopen actual application stores and sample native process residency with pinned products."""
from contextlib import contextmanager
import http.client
import json
import os
from pathlib import Path
import platform
import runpy
import socket
import subprocess
import sys
import tempfile
import time
from .products import original as pinned_original
from .common import ROOT, PIN,PORT,check_cli,load,run


def version(binary):
    info=json.loads(run(binary,"version","--format","json"))
    if info["commit"] != PIN:
        raise ValueError(f"expected pinned Rust application {PIN}, got {info['commit']}")
    return info


def directory_bytes(root):
    return sum(p.stat().st_size for p in root.rglob("*") if p.is_file() and p.name!="node.log")


def reopen(out,args):
    original=pinned_original(out,args)
    candidate=check_cli(args.candidate,"stored-reopen candidate") if args.candidate else original
    versions={str(p):version(p) for p in {original,candidate}}
    suite=PORT/"tests/upstream"
    sys.path.insert(0,str(suite))
    check=runpy.run_path(str(suite/"storage_reopen.py"))
    rows=[]
    for left,right in ([(original,candidate),(candidate,original)] if args.candidate else [(original,original)]):
        with tempfile.TemporaryDirectory(dir=out,prefix="store-") as tmp:
            root=Path(tmp)
            start=time.monotonic_ns()
            documents=check["reopen"](left,right,root)
            elapsed=time.monotonic_ns()-start
            assert len(documents)==2 and [d["label"] for d in documents]==["after","other"]
            rows.append({"writer":str(left),"reopener":str(right),"complete_fixture_wall_ns":elapsed,
                         "closed_store_bytes":directory_bytes(root),"documents":documents})
    if len(rows)==2: assert rows[0]["documents"]==rows[1]["documents"]
    return {"source":"live original storage_reopen.py", "product_versions":versions,"observations":rows,
            "scope":"Each direction creates 239 padding collections, materializes a two-byte physical index, updates and inserts through a reopened store and verifies postings after reopening again. Elapsed time includes the full fixture. A single supplied binary qualifies self-reopen only."}


def rss(pid):
    if platform.system()=="Darwin":
        return {"resident_bytes":int(run("ps","-o","rss=","-p",str(pid)).strip())*1024}
    status=Path(f"/proc/{pid}/status").read_text().splitlines()
    result={}
    for name,key in (("VmRSS","resident_bytes"),("VmHWM","resident_high_water_bytes")):
        line=next(x for x in status if x.startswith(name+":"))
        value,unit=line.split()[1:]
        assert unit=="kB"
        result[key]=int(value)*1024
    return result


@contextmanager
def server(binary,store,evidence,public):
    """Use the saved public server command and its 50 ms TCP readiness polling."""
    evidence.mkdir(parents=True,exist_ok=True)
    with socket.socket() as sock:
        sock.bind(("127.0.0.1",0)); port=sock.getsockname()[1]
    argv=[str(binary),"start","--rootdir",str(store),"--url",f"127.0.0.1:{port}",*public["START_OPTIONS"]]
    receipt={"argv":argv}
    with (evidence/"server.log").open("wb") as log:
        start=time.monotonic_ns()
        process=subprocess.Popen(argv,cwd=evidence,stdout=log,stderr=subprocess.STDOUT,
                                 env={**os.environ,**public["SERVER_ENV"]})
        try:
            while True:
                if process.poll() is not None: raise RuntimeError(f"server exited: {evidence/'server.log'}")
                try:
                    with socket.create_connection(("127.0.0.1",port),timeout=.2):break
                except OSError:
                    if time.monotonic_ns()-start>30_000_000_000: raise TimeoutError("server did not listen")
                    time.sleep(.05)
            receipt["launch_to_tcp_ready_ns"]=time.monotonic_ns()-start
            conn=http.client.HTTPConnection("127.0.0.1",port,timeout=30)
            try:yield process,conn,receipt
            finally:conn.close()
        finally:
            if process.returncode is None:
                process.terminate()
                deadline=time.monotonic()+20
                while True:
                    pid,status,usage=os.wait4(process.pid,os.WNOHANG)
                    if pid: break
                    if time.monotonic()>=deadline:
                        process.kill();pid,status,usage=os.wait4(process.pid,0);break
                    time.sleep(.01)
                process.returncode=os.waitstatus_to_exitcode(status)
                receipt["exit"]=process.returncode
                receipt["peak_process_rss_bytes"]=usage.ru_maxrss*(1 if platform.system()=="Darwin" else 1024)
            (evidence/"server.json").write_text(json.dumps(receipt,indent=2)+"\n")
    if process.returncode!=0: raise RuntimeError(f"server exited with {process.returncode}")


def startup(out,args):
    binary=pinned_original(out,args)
    info=version(binary)
    public=runpy.run_path(str(PORT/"bench/query_policy/public.py"))
    rows=[]
    with tempfile.TemporaryDirectory(dir=out,prefix="regolith-") as tmp:
        store=Path(tmp)
        for stage in ("empty","one-collection-reopen"):
            evidence=out/stage
            with server(binary,store,evidence,public) as (proc,conn,receipt):
                ready=rss(proc.pid)
                start=time.monotonic_ns()
                if stage=="empty":
                    result,*_=public["request"](conn,"collections","type Entries { seq: Int label: String }",text=True)
                    assert result[0]["Name"]=="Entries"
                    created=public["query"](conn,'mutation { add_Entries(input: {seq: 1, label: "before"}) { _docID seq label } }')[0]["add_Entries"]
                    assert len(created)==1 and created[0]["label"]=="before"
                else:
                    assert public["query"](conn,"{Entries{_docID seq label}}")[0]["Entries"]==created
                body_time=time.monotonic_ns()-start
                after=rss(proc.pid)
            rows.append({"stage":stage,"launch_to_tcp_ready_ns":receipt["launch_to_tcp_ready_ns"],
                         "ready":ready,"after_operations":after,"peak_process_rss_bytes":receipt["peak_process_rss_bytes"],"operations_wall_ns":body_time,
                         "closed_store_bytes":directory_bytes(store)})
    return {"source":"live stored Regolith service using original server harness","product":str(binary),
            "version":info,"observations":rows,
            "scope":"Fresh process launch to observed TCP readiness includes the original 50 ms polling interval. RSS is sampled while the process lives. wait4 reports the peak of that particular server after clean exit. Database-open time inside an existing process is available separately in the archived upstream study."}


def cpu_ticks(pid,public):
    if platform.system()=="Linux":
        return public["cpu_ticks"](pid),os.sysconf("SC_CLK_TCK")
    from decimal import Decimal
    stamp=run("ps","-o","time=","-p",str(pid)).strip()
    total=Decimal(0)
    if "-" in stamp:
        days,stamp=stamp.split("-",1); total=Decimal(days)*86400
    remainder=Decimal(0)
    for field in stamp.split(":"):
        remainder=60*remainder+Decimal(field)
    return int(100*(total+remainder)),100


def seed_rows(public,conn):
    public["request"](conn,"collections","type Rows { rank: Int payload: String }",text=True)
    values=",".join("{rank:%d,payload:%s}"%(i,json.dumps(public["fixture_payload"]("Rows",i))) for i in range(65))
    created=public["query"](conn,f"mutation {{ add_Rows(input:[{values}]) {{ {public['FIELDS']} }} }}")[0]["add_Rows"]
    rows=sorted(created,key=lambda row:row["rank"])
    assert [r["rank"] for r in rows]==list(range(65))
    return rows


def stored_requests(out,args):
    """Replay complete HTTP rows and page flags, with store preparation outside the two clocks."""
    import shutil
    original=pinned_original(out,args)
    products=[("original",original)]
    if args.candidate:products.append(("substituted",check_cli(args.candidate,"candidate application")))
    versions={label:version(exe) for label,exe in products}
    public=runpy.run_path(str(PORT/"bench/query_policy/public.py"))
    results=[]
    with tempfile.TemporaryDirectory(dir=out,prefix="seed-") as seed:
        seed=Path(seed)
        with server(original,seed,out/"seed-server",public) as (_,conn,_):
            rows=seed_rows(public,conn)
            public["request"](conn,"index",{"name":"by_rank","collection":"Rows","fields":["rank"]})
        fields=public["FIELDS"]; page=rows[-8:]
        cases=[("offset-page",f"{{ page: Rows(order:{{payload:ASC}},offset:32,limit:8) {{ {fields} }} }}",
                {"page":rows[32:40]}),
               ("backward-page",f"{{ _cursor {{ Rows(order:{{rank:ASC}},last:8) {{ {fields} }} "
                "_pageInfo { hasNext hasPrev startCursor endCursor } } }",
                {"_cursor":{"Rows":page,"_pageInfo":{"hasNext":False,"hasPrev":True,
                        "startCursor":public["token"](page[0]),"endCursor":public["token"](page[-1])}}})]
        for label,binary in products:
            for name,query,expected in cases:
                for block in range(args.samples):
                    evidence=out/f"{label}-{name}-{block}"
                    with tempfile.TemporaryDirectory(dir=out,prefix="closed-copy-") as work:
                        clone=Path(work)/"db";shutil.copytree(seed,clone)
                        with server(binary,clone,evidence,public) as (proc,conn,_):
                            for phase,count in (("first",1),("repeated",min(args.calls,64))):
                                if phase=="repeated":
                                    for _ in range(3):assert public["query"](conn,query)[0]==expected
                                tick_start,hz=cpu_ticks(proc.pid,public); start=time.monotonic_ns()
                                responses=[public["query"](conn,query) for _ in range(count)]
                                wall=time.monotonic_ns()-start; tick_end,_=cpu_ticks(proc.pid,public)
                                assert all(body==expected for body,_,_,_ in responses)
                                results.append({"arm":label,"shape":name,"phase":phase,"block":block,"completed":count,
                                    "batch_wall_ns_per_request":wall/count,
                                    "request_sum_ns_per_request":sum(r[1] for r in responses)/count,
                                    "server_cpu_ticks_per_request":(tick_end-tick_start)/count,"server_cpu_hz":hz})
    return {"source":"live pinned stored HTTP application", "versions":versions,"documents":65,"observations":results,
            "scope":"Each shape starts a fresh server on a copy of the same closed Regolith fixture. First and repeated phases share one connection. Payload ordering, full response rows and cursor page flags are checked. This 65-document fixture has no supplied before token. The original five-product study used 8,194 documents and a separately observed keyed seek."}


def index_materialization(out,args):
    import shutil
    binary=pinned_original(out,args)
    products=[("original",binary)]
    if args.candidate: products.append(("substituted",check_cli(args.candidate,"candidate application")))
    versions={label:version(exe) for label,exe in products}
    public=runpy.run_path(str(PORT/"bench/query_policy/public.py"))
    query="{Rows(filter:{rank:{_eq:32}}){_docID rank payload}}"
    results=[]
    def fetches(node):
        if isinstance(node,dict):return node.get("indexFetches",0)+sum(fetches(v) for v in node.values())
        if isinstance(node,list):return sum(fetches(v) for v in node)
        return 0
    def verify(conn,expected):
        assert public["query"](conn,query)[0]==expected
        explain=public["query"](conn,"query @explain(type:execute) "+query)[0]
        return fetches(explain)
    with tempfile.TemporaryDirectory(dir=out,prefix="unindexed-") as seed:
        seed=Path(seed)
        with server(binary,seed,out/"seed-server",public) as (_,conn,_):rows=seed_rows(public,conn)
        for label,product in products:
            for sample in range(args.samples):
                with tempfile.TemporaryDirectory(dir=out,prefix="indexed-") as temp:
                    clone=Path(temp)/"db";shutil.copytree(seed,clone)
                    expected={"Rows":[rows[32]]}
                    with server(product,clone,out/f"{label}-{sample}-install",public) as (process,conn,_):
                        assert verify(conn,expected)==0
                        ticks,hz=cpu_ticks(process.pid,public)
                        reply,wall,_,_=public["request"](conn,"index",{"name":"by_rank","collection":"Rows","fields":["rank"]})
                        after,_=cpu_ticks(process.pid,public)
                        indexed=verify(conn,expected)
                        assert indexed>0
                    disk=directory_bytes(clone)
                    with server(product,clone,out/f"{label}-{sample}-reopen",public) as (_,conn,_):
                        reopened=verify(conn,expected)
                        assert reopened>0
                    results.append({"arm":label,"sample":sample,"indexed_documents":len(rows),
                        "create_index_request_ns":wall,"server_cpu_ticks":after-ticks,"server_cpu_hz":hz,
                        "closed_store_bytes_after_index":disk,"index_fetches_before_reopen":indexed,
                        "index_fetches_after_reopen":reopened,"index_response":reply})
    return {"source":"live pinned Regolith index creation on a closed unindexed fixture","versions":versions,
            "observations":results,"scope":"The clock begins with 65 existing documents and ends when the index-creation response is read and decoded. Returned rows and physical index fetches are checked before and after reopening, outside the timed request. This measures materialization and its HTTP boundary."}


def public_graphql(out,args):
    binary=pinned_original(out,args)
    info=version(binary)
    original=ROOT/"docs/vive/research/defradb-2026-10-25/semantic-probes"
    with tempfile.TemporaryDirectory(dir=out,prefix="graphql-") as directory:
        scratch=Path(directory)
        with socket.socket() as sock:
            sock.bind(("127.0.0.1",0))
            port=sock.getsockname()[1]
        source=(original/"probe.py").read_text().replace("19112",str(port))
        script=scratch/"probe.py"
        script.write_text(source)
        run(sys.executable,script,env=dict(os.environ,DEFRA_PROBE_BINARY=str(binary)))
        current=load(scratch/"results-valid.json")
    saved=load(original/"results-valid.json")
    actual={row["name"]:row for row in current["results"]}
    expected={row["name"]:row for row in saved["results"]}
    if actual.keys()!=expected.keys():raise ValueError("public GraphQL observation names differ")
    for name,row in actual.items():
        if row!=expected[name]:raise ValueError(f"public GraphQL response differs at {name}: {row}")
    return {"source":"live canonical public GraphQL semantic probe and saved matching observations","cli":info,
            "observations":current["results"],"scope":"Original public queries over arrays, timestamps, numeric conditions and an eleven-field index including the recorded twelve-field rejection and post-fault health query."}
