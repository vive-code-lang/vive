"""Swap one issued N64 export object while retaining the rest of its registered decoder."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[3]))
from reservation_products import studies
from reservation_products.audio_codecs.issuer_pair import arm_command
from reservation_products.issued_sdk import link_client
from run import Products


def probe(cache, artifacts, origin, cc):
    study=studies()["n64-vadpcm"]
    base=study.output(cache)
    job_name=origin+"-author-whole-instructions-issuers"
    products=Products(cache,{}, {},None,[job_name])
    artifacts.mkdir(parents=True,exist_ok=True)
    job=study.jobs(products,artifacts)[0][0]
    gold=subprocess.check_output(job.qualification["corrected"])
    member="adpcm_decode_channel_with_extra.o"
    lib=study.manifest["registration"]["archive"]
    sdk=base.parent/"codec-sdk-game"/origin/"build"
    measured={}
    for base_role,member_role in (("r40","r40"),("after-unification","after-unification"),
                                  ("r40","after-unification"),("after-unification","r40")):
        label=base_role+"-with-"+member_role
        out=artifacts/label;out.mkdir(exist_ok=True)
        mixed=out/lib
        shutil.copyfile(base/"providers"/base_role/lib,mixed)
        replaced=out/member
        replaced.write_bytes(subprocess.check_output(["ar","p",base/"providers"/member_role/lib,member]))
        subprocess.run(["ar","rcs",mixed,replaced],check=True)
        old=base/origin/base_role
        link_client(sdk,(sdk/"src").resolve(),study.directory/"counter.c",out/"counter",cc,
                    [old/"libavcodec-adpcm.o",mixed],flags=study.manifest.get("client_flags",{}).get("counter",[]))
        result=subprocess.check_output(arm_command(job.qualification[base_role],old,out,label))
        if result!=gold:raise ValueError(label+" changed the author PCM or retained first frame")
        result=json.loads(subprocess.check_output(arm_command(job.commands[base_role],old,out,label)))
        measured[label]={"guest_instructions":result["guest_instructions"],"complete_pcm_bytes":len(gold)}
    return {"member":member,"origin":origin,"job":job_name,"observations":measured}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache",type=Path,default=os.environ.get("VIVE_FFMPEG_CACHE"),required="VIVE_FFMPEG_CACHE" not in os.environ)
    parser.add_argument("--origin",choices=("official","git"),default="official")
    parser.add_argument("--artifacts",type=Path,required=True)
    parser.add_argument("--cpu",type=int)
    parser.add_argument("--cc",default="clang")
    args=parser.parse_args()
    if args.cpu is not None:os.sched_setaffinity(0,{args.cpu})
    result=probe(args.cache.resolve(),args.artifacts.resolve(),args.origin,args.cc)
    (args.artifacts/"report.json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result))
