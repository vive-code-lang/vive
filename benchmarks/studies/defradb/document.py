"""Run the original canonical block transitions and isolate the complete genesis call."""
import base64
import hashlib
import os
import sys
import uuid
from .common import HERE, PORT, export, select_core, load, run

NAMESPACE=uuid.UUID("c94acbfa-dd53-40d0-97f3-29ce16c333fc")


def blocks(out,args):
    core=select_core(args)
    directory=PORT/"genesis_block"
    products={}
    for name,proc,caller in [("create","document_genesis","main.c"),("update","document_update","update_main.c"),
                             ("increment","document_counter_increment","increment_main.c"),
                             ("delete","document_delete","delete_main.c")]:
        unit=export(core,directory/(name+".vive"),proc,"vive_"+proc,out)
        exe=out/name
        run(os.environ.get("CC","clang"),"-std=c11","-O2","-I",core/"runtime",unit,directory/caller,"-o",exe)
        products[name]=exe
    for name,dependencies in [("create",["create"]),("update",["create","update"]),
                              ("increment",["create","increment"]),("delete",["delete"])]:
        run(sys.executable,directory/("test_"+name+".py"),*(products[d] for d in dependencies))
    exe=out/"genesis-clock"
    run(os.environ.get("CC","clang"),"-std=c11","-O2","-I",core/"runtime","-I",directory,
        out/"vive_document_genesis.c",HERE/"genesis_clock.c","-o",exe)
    history=load(PORT/"bootstrap_typed_client/natural-history.json")["blocks"]
    rows=[]
    successes={}
    for mode in range(4):
        samples=[]
        for _ in range(args.samples):
            lines=run(exe,str(mode),str(args.calls)).splitlines()
            elapsed,digest,*lengths=map(int,lines[0].split())
            fields=[bytes.fromhex(s) for s in lines[1:4]]
            identity=bytes.fromhex(lines[4])
            samples.append(elapsed/args.calls)
            if mode<3:
                for data,n in zip(fields,lengths):
                    assert data[n:]==bytes([0xad])*(len(data)-n)
                parent=fields[2][:lengths[2]]
                cid_frame=b"\x01\x71\x12\x20"+hashlib.sha256(parent).digest()
                text="b"+base64.b32encode(cid_frame).decode().lower().rstrip("=")
                docid="bae-"+str(uuid.uuid5(NAMESPACE,text))
                assert identity[:36]==cid_frame and identity[36:95].decode()==text and identity[111:].decode()==docid
                if mode==2:
                    assert docid=="bae-03f1335f-0558-5c3d-8f5f-c688330cccc9"
                    cids=["bafyreic4ud5nvziobbku5mnhp5l3f24dt2ob62t23tkavf3hipneltsu7q",
                          "bafyreihzx7b2xz7aw26hgewzberf4gmrrixriytyjywp7qipnfuqxiakaa",text]
                    assert all(buf[:n].hex()==history[cid]["body"] for buf,n,cid in zip(fields,lengths,cids))
                successes[mode]=fields
            else:
                assert lengths==[(1<<64)-1]*3 and fields==successes[2] and identity==bytes([0xad])*151
        rows.append({"shape":["zero-fields","one-field","two-fields","short-identity"][mode],
                     "field_and_parent_bytes":lengths if mode<3 else None, "ns_per_genesis_call":samples,
                     "calls_per_sample":args.calls, "result_digest":digest})
    return {"source":"live checked DefraDB document exports", "core_revision":run("git","-C",core,"rev-parse","HEAD").strip(),
            "registered_transition_fixtures":["create","update","increment","delete"], "observations":rows,
            "scope":"The clock includes complete field/parent encoding, hashing, CID and document identity. Compilation, CLI parsing, output validation and disk storage are outside the interval. The refusal uses a short identity span."}
