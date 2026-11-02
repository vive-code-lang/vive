"""Replay the original three G.722 encoder products against their saved wire bytes."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[3]))
from reservation_products.guest import instructions


def replay(cost, speech, artifacts, full):
    artifacts.mkdir(parents=True,exist_ok=True)
    rows=json.loads((cost/"result.json").read_text())
    selected=rows if full else [r for r in rows if (r["samples"],r["frames"],r["depth"],r["dsp"])==(160,1,1,1)]
    results=[]
    for row in selected:
        shape=[row[k] for k in ("samples","frames","depth","dsp")]
        name="-".join(map(str,shape))
        gold=(cost/(name+"-native.wire")).read_bytes()
        roles={}
        for arm in ("native","partial","complete"):
            profile=artifacts/(name+"-"+arm+".callgrind")
            command=["valgrind","--quiet","--tool=callgrind","--collect-atstart=no",
                     "--callgrind-out-file="+str(profile),cost/arm,*map(str,shape)]
            wire=subprocess.check_output(command,input=speech[:2*shape[0]*shape[1]])
            if wire!=gold:raise ValueError(f"{name}/{arm} changed the original encoded packet")
            roles[arm]={"original":row["instructions"][arm],"replayed":instructions(profile)}
        results.append({"samples":shape[0],"frames":shape[1],"depth":shape[2],"dsp":shape[3],
                        "wire_bytes":len(gold),"wire_sha256":hashlib.sha256(gold).hexdigest(),
                        "guest_instructions":roles})
    return results


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cost",type=Path,help="the original encoder qualification's cost directory")
    parser.add_argument("--speech",type=Path,required=True,help="G.191 inpsp.bin")
    parser.add_argument("--artifacts",type=Path,required=True)
    parser.add_argument("--all",action="store_true",help="all 16 original frame, trellis and DSP shapes")
    args=parser.parse_args()
    result=replay(args.cost,args.speech.read_bytes(),args.artifacts,args.all)
    (args.artifacts/"report.json").write_text(json.dumps(result,indent=2)+"\n")
    print(f"{len(result)} original G.722 shapes, {3*len(result)} checked role outputs")
