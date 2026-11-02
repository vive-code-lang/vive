"""Run an archived marked AVCodec client and compare its complete PCM or coded output."""
import argparse
import json
import os
from pathlib import Path
import struct
import subprocess
import sys


def unpack_retained(output):
    pos=0
    frames=[]
    while pos<len(output):
        size=struct.unpack_from(">I",output,pos)[0]
        pos+=4
        frames.append(output[pos:pos+size])
        pos+=size
    if len(frames)<2 or frames[-1]!=frames[0]:
        raise ValueError("first AVFrame did not survive decoder close")
    return b"".join(frames[:-1])


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("action",choices=("measure","qualify"))
    p.add_argument("metric",choices=("instructions","resident"))
    p.add_argument("--gold",type=Path,required=True)
    p.add_argument("--profile",type=Path,required=True)
    p.add_argument("--stdin",type=Path)
    p.add_argument("--region")
    p.add_argument("--book",type=Path)
    p.add_argument("--held-frame",action="store_true")
    args,command=p.parse_known_args()
    command=command[1:] if command[0]=="--" else command
    expected=args.gold.read_bytes()
    env=os.environ.copy()
    if args.book:
        env["N64_CODEBOOK"]=args.book.read_bytes().hex()
    if args.metric=="instructions" and args.action=="measure":
        valgrind=["valgrind","--quiet","--tool=callgrind","--collect-atstart=no",
                  "--callgrind-out-file="+str(args.profile)]
        if args.region:
            valgrind.append("--toggle-collect="+args.region)
        command=[*valgrind,*command]
    output=subprocess.check_output(command,input=args.stdin.read_bytes() if args.stdin else None,env=env)
    if args.metric=="resident":
        repeats,packets,received,cpu,wall=map(int,output.split())
        if received!=len(expected):
            raise ValueError("incomplete resident packet output")
        fields={"operation_ns":wall,"operation_cpu_ns":cpu,"received_bytes":received,
                "packets":packets*repeats}
    else:
        if args.held_frame:
            output=unpack_retained(output)
        if output!=expected:
            raise ValueError("complete marked packet output differs from the independent reference")
        if args.action=="measure":
            profile=dict(line.split(": ",1) for line in args.profile.read_text().splitlines()
                         if line.startswith(("events: ","totals: ")))
            events=dict(zip(profile["events"].split(),map(int,profile["totals"].split())))
            if not 0<events["Ir"]<2**63:
                raise ValueError("invalid guest instruction count")
            fields={"guest_instructions":events["Ir"],"verified_bytes":len(expected)}
    if args.action=="qualify":
        sys.stdout.buffer.write(expected)
    else:
        print(json.dumps(fields))


if __name__=="__main__":
    main()
