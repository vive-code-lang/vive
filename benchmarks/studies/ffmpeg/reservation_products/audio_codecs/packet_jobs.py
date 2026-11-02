"""Measure a registered FFmpeg packet operation using its original C observer."""
import json
from pathlib import Path
import sys

from model import Job


def packet_job(name,work,programs,gold,metric,units,unit,*,stdin=None,regions=None,book=None,held_frame=False):
    observer=Path(__file__).with_name("packet_observe.py")
    def commands(action):
        calls={}
        for role,command in programs.items():
            args=[sys.executable,"-I",observer,action,metric,"--gold",gold,
                  "--profile",work/(name+"-"+role+".callgrind")]
            if stdin is not None:
                args.extend(("--stdin",stdin))
            if regions is not None:
                args.extend(("--region",regions[role]))
            if book is not None:
                args.extend(("--book",book))
            if held_frame:
                args.append("--held-frame")
            calls[role]=[*args,"--",*command]
        return calls
    return Job(name,commands("measure"),Path.read_bytes,units,unit,
               qualification=commands("qualify"),inner_timer=lambda output:json.loads(output.read_text()))
