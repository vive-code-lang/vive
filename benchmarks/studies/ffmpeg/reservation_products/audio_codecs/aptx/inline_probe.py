"""Hold the historical aptX compiler and source fixed while removing its private inline hint."""
import argparse
import json
import os
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[3]))
from reservation_products import studies
from reservation_products.audio_codecs.codec_sdk import registration,stock
from reservation_products.audio_codecs.issuer_pair import arm_command,source_for_issuer
from reservation_products.issued_sdk import export_source
from reservation_products.prepare import source_exporter
from run import Products,execute


def probe(args):
    study=studies()["aptx"]
    role=study.manifest["issuer_comparison"]["provider"]
    new="historical-default-inlining"
    original=study.source(args.sources,role)
    core=study.source(args.sources,study.manifest["compiler"])/"core"
    source,changes=source_for_issuer(study,args,new,original,core)
    args.native_c=source_exporter(study,args,study.manifest["compiler"])
    provider=export_source(study,args,new,source,study.manifest["registration"]["module"])
    names=[]
    for origin in args.origin:
        upstream,sdk=stock(study,args,origin)
        registration(study,args,origin,new,upstream,sdk,provider,source_role=role)
        names.extend(origin+"-"+mode+"-decode-file" for mode in ("aptx","aptx-hd"))
    products=Products(args.cache,{}, {},args.sources,names)
    jobs=study.jobs(products,args.artifacts)[0]
    result=[]
    for job in jobs:
        origin=job.name.split("-",1)[0]
        root=study.output(args.cache)/origin
        commands={"native":job.commands["native"],role:job.commands[role],
                  new:arm_command(job.commands[role],root/role,root/new,new)}
        for name in ("before-unification","after-unification"):
            commands[name]=arm_command(job.commands[role],root/role,root/name,name)
        gold=None
        for name,command in commands.items():
            output=args.artifacts/(job.name+"-"+name+".pcm")
            execute(command,output)
            observed=job.observe(output)
            if gold is None:gold=observed
            if observed!=gold:raise ValueError(job.name+"/"+name+" changed the decoded PCM")
        names=list(commands);samples=[]
        for round_id in range(args.rounds):
            order=names[round_id%len(names):]+names[:round_id%len(names)]
            for name in order:
                sample=execute(commands[name],args.artifacts/(job.name+"-timed.pcm"))
                samples.append({"arm":name,"round":round_id,**sample})
        result.append({"job":job.name,"pcm_bytes":len(gold),"samples":samples})
    return {"source_edits":changes,"cpu":args.cpu,"jobs":result}


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cache",type=Path,default=os.environ.get("VIVE_FFMPEG_CACHE"),required="VIVE_FFMPEG_CACHE" not in os.environ)
    p.add_argument("--sources",type=Path)
    p.add_argument("--artifacts",type=Path,required=True)
    p.add_argument("--origin",action="append",choices=("official","git"))
    p.add_argument("--rounds",type=int,default=3)
    p.add_argument("--cpu",type=int)
    p.add_argument("--cc",default="clang")
    args=p.parse_args()
    args.cache=args.cache.resolve();args.artifacts=args.artifacts.resolve()
    args.sources=(args.sources or args.cache/"historical/sources").resolve()
    args.origin=args.origin or ["official"];args.jobs=2;args.tools={};args.archive=args.cache/"n8.1.1.tar.gz"
    args.artifacts.mkdir(parents=True,exist_ok=True)
    if args.cpu is not None:os.sched_setaffinity(0,{args.cpu})
    result=probe(args)
    (args.artifacts/"report.json").write_text(json.dumps(result,indent=2)+"\n")
    print(f"{len(result['jobs'])} aptX decode jobs, {args.rounds} rotated rounds")
