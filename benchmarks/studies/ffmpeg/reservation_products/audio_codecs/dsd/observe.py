"""Count the two original AVCodec calls and compare the retained packet/frame after close."""
import json
from pathlib import Path
import subprocess
import sys

mode,program,codec,media_path,destination=sys.argv[1:]
media=Path(media_path)
held=Path(destination+".held")
profile=Path(destination+".cg")
command=[program,codec,media/"first.dsd",held]
if mode=="count":
    command=["valgrind","--quiet","--tool=callgrind","--collect-atstart=no",
             "--toggle-collect=avcodec_send_packet","--toggle-collect=avcodec_receive_frame",
             "--callgrind-out-file="+str(profile),*command]
pcm=subprocess.check_output(command)
retained=held.read_bytes()
if pcm!=(media/"first.pcm").read_bytes() or retained!=(media/(codec+".held")).read_bytes():
    raise ValueError("decoded PCM or retained packet/frame differs")
if mode=="qualify":
    sys.stdout.buffer.write(pcm+retained)
else:
    rows=dict(line.split(": ",1) for line in profile.read_text().splitlines() if line.startswith(("events: ","totals: ")))
    ir=dict(zip(rows["events"].split(),map(int,rows["totals"].split())))["Ir"]
    if not 0<ir<2**63:
        raise ValueError("invalid Callgrind count")
    print(json.dumps({"guest_instructions":ir,"pcm_bytes":len(pcm),"held_bytes":len(retained)}))
