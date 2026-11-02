"""Observe the original resident timer or its separately marked AVCodec counter."""
import json
from pathlib import Path
import subprocess
import sys


action, metric, root, counter_arguments, count, repeat, tape, gold, destination = sys.argv[1:]
base=Path(root)
expected=Path(gold).read_bytes()
if metric=="resident":
    runs=repeat if action=="measure" else "1"
    result=subprocess.check_output([base/"resident",count,runs,tape,gold])
    reps,frames,samples,cpu,wall=map(int,result.split())
    if reps!=int(runs) or frames!=int(count):
        raise ValueError("incomplete registered decode")
    fields={"operation_ns":wall,"operation_cpu_ns":cpu,"replays":reps,
            "packets_per_replay":frames,"samples_per_channel":samples,"verified_pcm_bytes":len(expected)}
else:
    cmd=[base/"counter",*([count] if counter_arguments=="count,tape" else []),tape]
    if action=="measure":
        cmd=["valgrind","--quiet","--tool=callgrind","--collect-atstart=no","--trace-children=no",
             "--cache-sim=no","--branch-sim=no","--callgrind-out-file="+destination,*cmd]
    pcm=subprocess.check_output(cmd)
    if pcm!=expected:
        raise ValueError("complete marked decoder PCM differs")
    if action=="measure":
        lines=dict(line.split(": ",1) for line in Path(destination).read_text().splitlines()
                   if line.startswith(("events: ","totals: ")))
        events=dict(zip(lines["events"].split(),map(int,lines["totals"].split())))
        if not 0 < events["Ir"] < 2**63:
            raise ValueError("invalid guest instruction counter")
        fields={"guest_instructions":events["Ir"],"verified_pcm_bytes":len(pcm),"marked_packets":int(count)}
if action=="qualify":
    sys.stdout.buffer.write(expected)
else:
    print(json.dumps(fields))
