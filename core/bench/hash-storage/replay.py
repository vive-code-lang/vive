"""Reproduce the hash storage timing table from retained process rows."""
import argparse
import gzip
from itertools import product
import json
from math import ceil
from pathlib import Path
import tempfile

from measure import ARMS, HERE, KINDS, LAYOUTS, MODES, SIZES, model, write_ratios


def replay(source,tmp):
    for kind in ("samples","groups"):
        name=f"hash-{kind}.jsonl"
        (tmp/name).write_bytes(gzip.decompress((source/(name+".gz")).read_bytes()))
    protocol=json.loads((source/"hash-protocol.json").read_text())
    assert protocol["calibration"]=="equal target time per arm" and protocol["seed"]==809243
    cases=set(product(KINDS,SIZES,MODES,LAYOUTS))
    assert set(map(tuple,protocol["cases"]))==cases
    orders=[["vive","rust"],["rust","vive"]]*4
    assert protocol["orders"]==orders and protocol["target_ms"]==175
    sample=[json.loads(x) for x in (tmp/"hash-samples.jsonl").read_text().splitlines()]
    by={r["pid"]:r for r in sample};assert len(by)==len(sample)
    pilots={}
    for r in sample:
        k,n,m,_=r["case"];value,elapsed=map(int,r["stdout"].split())
        assert r["affinity"]==[protocol["cpu"]] and r["status"]==0 and not r["stderr"]
        assert elapsed==r["elapsed_ns"] and value==model(n,m)[0]*r["repeats"]%(1<<64)
        if r["phase"]=="pilot":pilots.setdefault((tuple(r["case"]),r["arm"]),[]).append(r)
    assert set(pilots)==set(product(cases,ARMS))
    repeats={}
    for key,(first,second) in pilots.items():
        n=max(1,ceil(45_000_000/first["elapsed_ns"]))
        assert first["repeats"]==1 and second["repeats"]==n
        repeats[key]=max(1,ceil(protocol["target_ms"]*1_000_000*n/second["elapsed_ns"]))
    accepted=set();full=[]
    groups=[json.loads(x) for x in (tmp/"hash-groups.jsonl").read_text().splitlines()]
    for g in groups:
        case,block=tuple(g["case"]),g["block"]
        pair=[by[p] for p in g["pids"]];full+=g["pids"]
        assert [r["arm"] for r in pair]==g["order"]==orders[block]
        assert all(tuple(r["case"])==case and r["block"]==block and r["phase"]=="full" and
                   r["repeats"]==repeats[case,r["arm"]] for r in pair)
        assert g["accepted"]==all(not r["sibling_ticks"] and r["cpu_wall"]>=.98 for r in pair)
        if g["accepted"]:
            assert (case,block) not in accepted
            accepted.add((case,block))
    assert len(set(full))==len(full) and set(full)=={r["pid"] for r in sample if r["phase"]=="full"}
    assert accepted==set(product(cases,range(8)))
    write_ratios(tmp,"hash")
    assert (source/"hash-ratios.tsv").read_bytes()==(tmp/"hash-ratios.tsv").read_bytes()
    q=json.loads((source/"qualification.json").read_text())
    assert len(groups)==q["attempted_pairs"] and len(accepted)==q["accepted_pairs"] and len(sample)==q["sample_children"]
    print(f"{len(repeats)} repeat counts, {len(groups)} admissions and all {len(cases)} timing rows reproduced")


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument("results",type=Path,nargs="?",default=HERE/"results")
    with tempfile.TemporaryDirectory() as tmp:replay(ap.parse_args().results,Path(tmp))
