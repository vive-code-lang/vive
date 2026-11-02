#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Collect the bounded worker video-product reports and paired per-cell observations."""
import argparse
import gzip
import json
from pathlib import Path
import statistics
from collections import defaultdict

PROFILES=("mjpeg-scan","jls-scan","jls-sample","jls-state","jls-golomb","h264-luma","h264-chroma",
          "h264-conformance","h264-callback","h264-nal-workspace","idct-callback","idct-decode","png-registered","png-inflate","png-raster","png-command","qtrle-first","qtrle-selected","packed")
TARGET={"mjpeg-scan":"ordinary","jls-scan":"lossless","jls-sample":"local","jls-state":"local","jls-golomb":"local",
        "h264-luma":"four-sample","h264-chroma":"packed","h264-conformance":"four-sample","h264-callback":"four-sample",
        "png-raster":"window","png-command":"window","png-registered":"packed","idct-callback":"selected","idct-decode":"selected","h264-nal-workspace":"packed","qtrle-first":"packed","qtrle-selected":"stripe","packed":"selected"}


def metrics(profile,doc):
    groups=defaultdict(lambda:defaultdict(dict));admissions=[];warm=0;command=0;samples=0
    def add(cell,field,block,arm,value):
        groups[(cell,field)][block][arm]=value
    if profile=="png-inflate":
        for cell in doc["cases"]:
            times=cell["elapsed_ns"];samples+=len(times);warm+=sum(times)
            admissions.extend(cell.get("attempts",[]))
            for i,value in enumerate(times):add(cell["content"],"inflate_ns",i,"zlib",value)
        return groups,admissions,warm,command,samples
    if profile=="png-raster":
        admissions.extend(doc["groups"])
        for r in doc["observations"]:
            shape=f'{r["width"]}x{r["height"]}/{r["channels"]}/adam{r["adam7"]}/{r["link_order"]}'
            add(shape,"raster_ns_per_frame",r["block"],r["arm"],r["elapsed_ns"]/r["calls"])
            samples+=1;warm+=r["elapsed_ns"]
        return groups,admissions,warm,command,samples
    for cell in doc["cases"]:
        admissions.extend(cell.get("groups",[]))
        for r in cell["samples"]:
            samples+=1;arm=r["arm"];block=r["round"]
            if profile=="h264-callback":
                name=f'{r["depth"]}bit/{r["width"]}/phase{r["phase"]}/stride{r["stride_sign"]}'
                add(name,"qpel_ns_per_call",block,arm,r["callback_ns"]/r["calls"]);warm+=r["callback_ns"]
            elif profile=="h264-nal-workspace":
                name=f'{cell["case"]}/padding{cell["small_padding"]}'
                add(name,"extract_and_length_ns_per_call",block,arm,r["elapsed_ns"]/r["items"]);warm+=r["elapsed_ns"]
            elif profile.startswith("idct-"):
                name=cell["case"];add(name,"idct_ns_per_item",block,arm,r["elapsed_ns"]/r["items"]);warm+=r["elapsed_ns"]
            elif profile=="png-registered":
                name=f'{cell["width"]}x{cell["height"]}/{cell["content"]}/{cell["layout"]}'
                add(name,"decoder_ns_per_frame",block,arm,r["decoder_ns"]/r["frames"]);warm+=r["decoder_ns"]
            elif profile.startswith("qtrle-"):
                name=f'{cell["width"]}x{cell["height"]}/{cell["profile"]}/hold{int(cell["hold_previous"])}'
                add(name,"decoder_ns_per_frame",block,arm,r["decoder_ns"]/r["frames"]);warm+=r["decoder_ns"]
            elif profile=="png-command":
                name=cell["name"]
                for key in ("process_cpu_ns","process_wall_ns"):add(name,key,block,arm,r[key])
                command+=r["process_wall_ns"]
            elif profile=="packed":
                name=f'{cell["width"]}x{cell["height"]}/{cell["format"]}/{cell["filter"]}/{cell["scope"]}'
                for key in ("workload_cpu_ns","wait4_user_ns","wait4_system_ns","wait4_cpu_ns","process_wall_ns","graph_cpu_ns","graph_wall_ns"):
                    if key in r:add(name,key,block,arm,r[key])
                if cell["scope"]=="resident":warm+=r["graph_cpu_ns"]
                else:command+=r["process_wall_ns"]
            else:
                name=cell["file"]+"/"+cell["scope"]
                if cell["scope"]=="command":
                    for key in ("process_cpu_ns","process_wall_ns"):add(name,key,block,arm,r[key])
                    command+=r["process_wall_ns"]
                else:
                    key="resident_cpu_ns" if "resident_cpu_ns" in r else "resident_wall_ns"
                    add(name,key,block,arm,r[key]);warm+=r[key]
    return groups,admissions,warm,command,samples


def dump_gzip(path,value):
    with path.open("wb") as raw,gzip.GzipFile(filename="",mode="wb",fileobj=raw,mtime=0) as stream:
        stream.write(json.dumps(value,separators=(",",":"),ensure_ascii=False).encode())


def run(root,out,seeds,profiles,archived=None):
    out.mkdir(parents=True,exist_ok=True);raw={};cohorts=[];paired=[]
    for seed in seeds:
        cohort={};raw[str(seed)]=cohort
        for profile in profiles:
            doc=archived[str(seed)][profile] if archived is not None else json.loads((root/str(seed)/profile/"report.json").read_text())
            cohort[profile]=doc
            groups,admissions,warm,command,count=metrics(profile,doc)
            cohorts.append({"seed":seed,"study":profile,"samples":count,"cells":len({k[0] for k in groups}),
                "accepted_groups":sum(g.get("accepted",True) for g in admissions),
                "rejected_groups":sum(not g.get("accepted",True) for g in admissions),
                "warm_operation_ns":warm,"whole_command_wall_ns":command,"receiver_wall_ns":doc["receiver_wall_ns"]})
            for (name,metric),blocks in sorted(groups.items()):
                by_arm=defaultdict(list)
                for values in blocks.values():
                    for arm,value in values.items():by_arm[arm].append(value)
                target=TARGET.get(profile);ratios={}
                if target:
                    for reference in by_arm:
                        if reference==target:continue
                        values=[g[target]/g[reference] for g in blocks.values() if g[reference]>0]
                        if values:
                            q=statistics.quantiles(values,n=4,method="inclusive") if len(values)>1 else [values[0]]*3
                            ratios[reference]={"median":statistics.median(values),"quartiles":[q[0],q[2]],"paired_blocks":len(values)}
                paired.append({"seed":seed,"study":profile,"cell":name,"metric":metric,"arm_medians":{a:statistics.median(v) for a,v in by_arm.items()},
                               "ratio_numerator":target,"paired_ratios":ratios})
    dump_gzip(out/"samples.json.gz",raw);dump_gzip(out/"paired.json.gz",paired)
    meta=next(iter(raw.values()))[profiles[0]]
    h=meta["host"] if isinstance(meta["host"],dict) else meta["host_metadata"]
    snapshot={"host":h,"seeds":seeds,"study_count":len(profiles),"cohort_count":len(cohorts),"cohorts":cohorts,
              "samples":sum(c["samples"] for c in cohorts),"accepted_groups":sum(c["accepted_groups"] for c in cohorts),
              "rejected_groups":sum(c["rejected_groups"] for c in cohorts),
              "recipe":{"resident_decoder_repeats":6,"qpel_calls_per_class":256,"h264_conformance_frames":6,
                        "qtrle_cycles":6,"png_raster_calls_per_arm_and_block":1,"registered_png_small_frames":8,"registered_png_large_frames":4,"idct_batches":64,"idct_decoder_repeats":2,"packed_sd_frames":8,"packed_hd_frames":4},
              "intervals":"Warm operation totals sum only accepted in-process decoder, qpel, inflate, raster or graph clocks. Command totals sum accepted full subprocess wall time. Receiver wall time includes compilation, preparation, warmup, validation and any retrials."}
    (out/"snapshot.json").write_text(json.dumps(snapshot,indent=2)+"\n")
    if root is not None:
        size=root/"size/packed-products.json"
        if size.is_file():dump_gzip(out/"packed-sizes.json.gz",json.loads(size.read_text()))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    source=p.add_mutually_exclusive_group(required=True)
    source.add_argument("--reports",type=Path,help="source worker report directory")
    source.add_argument("--samples",type=Path,help="published samples.json.gz for offline regrading")
    p.add_argument("--out",type=Path,required=True)
    p.add_argument("--seeds",type=int,nargs="+",default=[8911,31891])
    p.add_argument("--profiles",nargs="+",choices=PROFILES,default=PROFILES)
    a=p.parse_args()
    archived=json.load(gzip.open(a.samples)) if a.samples else None
    run(a.reports,a.out,a.seeds,a.profiles,archived)
    if a.samples and (a.samples.parent/"packed-sizes.json.gz").is_file():
        size=json.load(gzip.open(a.samples.parent/"packed-sizes.json.gz"))
        dump_gzip(a.out/"packed-sizes.json.gz",size)

if __name__=="__main__":main()
