import csv
import gzip
import io
import json
from pathlib import Path
from statistics import median, quantiles
from collections import defaultdict

HERE = Path(__file__).resolve().parent
MASK = (1 << 64) - 1


def read(name):
    return json.loads(gzip.decompress((HERE / name).read_bytes()))


def words(n, shape):
    return [(i << 32) | (i // 2, (n-i)//2, ((17*i)^(i//2))%11, 7, (i^1) if i%1024<2 else i)[shape] for i in range(n)]


def output(study, original, mode):
    if study == "record":
        label = original["config"]["labels"][mode]
        raw = bytes.fromhex(original["source"]["candidate"]["records"][label])
        entries = [raw[i:i+8] for i in range(0,len(raw),8)]
        result = b"".join(sorted(entries,key=lambda x:int.from_bytes(x[4:],"little")))
        values = result
    else:
        n,shape,first,stop,_ = original["config"]["case_args"][mode]
        ordered = words(n,shape)
        ordered[first:stop] = sorted(ordered[first:stop],key=lambda x:x & 0xffffffff)
        result = b"".join(x.to_bytes(8,"little") for x in ordered)
        values = reversed(ordered)
    digest = 17
    for value in values:digest=(digest*131+value)&MASK
    if digest != int(original["digests"][str(mode)]):raise ValueError(("Complete model differs from the archived digest",study,mode))
    return result,digest


def regrade(study, original):
    processes={(r["pid"],r["start_utc_ns"]):r for r in original["subjects"]}
    for r in processes.values():
        checksum,ns=map(int,r["stdout"].split());mode=r["case"][2]
        if checksum != (int(original["digests"][str(mode)])*r["repeats"]&MASK) or ns!=r["elapsed_ns"] or r["status"]:
            raise ValueError(("Archived child changed",study,r["pid"]))
    cells=defaultdict(list)
    for g in original["groups"]:
        obs=[processes[tuple(k)] for k in g["processes"]]
        accept=all(r["cpu_wall"]>=.98 and r["sibling_ticks"]==0 for r in obs)
        if accept!=g["accepted"]:raise ValueError("Original admission changed")
        if accept:cells[tuple(g["case"])].append({r["arm"]:r["elapsed_ns"]/r["repeats"] for r in obs})
    rows=list(csv.DictReader(io.StringIO(original["paired_tsv"]),delimiter="\t"))
    for r in rows:
        m=original["config"]["labels"].index(r["operation"]);output(study,original,m)
        vals=cells[r["other"],int(r["n"]),m,r["layout"]]
        q=quantiles([v["vive"]/v["other"] for v in vals],n=4,method="inclusive")
        if q!=[float(r[k])for k in ("q25","paired_median","q75")] or len(vals)!=int(r["pairs"]):
            raise ValueError(("Original paired quantiles changed",study,r))
        if any(round(median(v[a]for v in vals))!=int(r[k])for a,k in (("vive","vive_ns"),("other","other_ns"))):
            raise ValueError(("Original arm median changed",study,r))
    return dict(children=len(processes),pilots=sum(r["phase"]=="pilot"for r in processes.values()),
                attempted_groups=len(original["groups"]),admitted_pairs=sum(map(len,cells.values())),
                cells=len(rows),paired_quantiles=3*len(rows),arm_medians=2*len(rows))
