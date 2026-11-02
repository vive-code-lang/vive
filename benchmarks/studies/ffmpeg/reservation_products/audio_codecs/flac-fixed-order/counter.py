"""Read the measured checked entry and the public fixed predictor's own guest events."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys


def worker(profile,functions):
    names={}
    own=calls=0
    fn=target=None
    inclusive=False
    for line in profile.splitlines():
        match=re.match(r"(c?fn)=\((\d+)\)(?: (.+))?",line)
        if match:
            kind,number,name=match.groups()
            if name:names[number]=name
            if kind=="fn":fn=number
            else:target=number
        elif line.startswith("calls="):
            if names.get(target) in functions:calls+=int(line[6:].split()[0])
            inclusive=True
        elif re.match(r"^(?:[-+*\d]|0x)",line):
            if inclusive:inclusive=False
            elif names.get(fn) in functions:own+=int(line.split()[-1])
    return own,calls


def main():
    program,entry,batch,info,fmt,digest,profile=sys.argv[1:]
    output=subprocess.check_output(["valgrind","--quiet","--tool=callgrind","--cache-sim=no","--branch-sim=no",
        "--collect-atstart=no","--toggle-collect="+entry,"--callgrind-out-file="+profile,
        program,"pcm",batch,info,fmt,"1"])
    if hashlib.sha256(output).hexdigest()!=digest:raise ValueError("registered PCM differs")
    raw=Path(profile).read_text()
    rows=dict(line.split(": ",1) for line in raw.splitlines() if line.startswith(("events: ","totals: ")))
    ir=dict(zip(rows["events"].split(),map(int,rows["totals"].split())))["Ir"]
    if not 0<ir<2**63:raise ValueError("invalid FLAC entry Ir")
    values={"guest_instructions":ir,"pcm_bytes":len(output)}
    if entry=="vive_flac_frame":
        values["fixed_worker_instructions"],values["fixed_worker_calls"]=worker(raw,{"vv_p_24"})
    elif entry=="flac_decode_frame":
        values["fixed_worker_instructions"],values["fixed_worker_calls"]=worker(raw,{"decode_subframe_fixed","decode_subframe_fixed_wide","decode_subframe_fixed_33bps"})
    print(json.dumps(values))


if __name__=="__main__":
    main()
