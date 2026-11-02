"""Verify raw DST output, guarded allocation contents and references held after close."""
import json
from pathlib import Path
import subprocess
import sys


def main():
    action,mode,role,folder,media,work=sys.argv[1:]
    folder,media,work=Path(folder),Path(media),Path(work)
    wire=media/"stereo.dsd"
    if mode=="buffer-fill":
        values=[subprocess.check_output([folder/"preload",str(fill),wire]) for fill in (0,255)]
        count=sum(a!=b for a,b in zip(*values))
        if any(len(data)!=37632 for data in values) or bool(count)!=(role=="native"):
            raise ValueError("incorrect raw DST dependence on previous buffer contents")
        if role!="native" and values[0]!=(media/"complete.pcm").read_bytes()[:37632]:
            raise ValueError("repaired DST differs from the direct DSD decoder")
        fields={"pcm_bytes":37632,"bytes_changed_with_buffer_fill":count}
        observation=b"raw DST buffer-fill behavior qualified\n"
    else:
        pcm=work.with_suffix(".pcm")
        held=work.with_suffix(".held")
        how=mode.removeprefix("held-")
        trace=subprocess.check_output([folder/"owned",how,wire,pcm,held],text=True)
        data=pcm.read_bytes()
        kept=held.read_bytes()
        gold=(media/"skipped.pcm").read_bytes()
        expected=b"\0"+wire.read_bytes()[:9408]+gold[:37632]
        released="released packet=1,0,1 frame=1,0,1" if how=="skip" else "released packet=1,1,1 frame=1,1,1"
        if data!=gold or kept!=expected or trace.splitlines()[-1]!=released or (how=="short" and "rc=-1094995529" not in trace):
            raise ValueError("incorrect DST PCM, rejection or held-reference release")
        fields={"pcm_bytes":len(data),"held_bytes":len(kept),"truncated_packet_refused":int(how=="short")}
        observation=data+kept
    if action=="qualify":
        sys.stdout.buffer.write(observation)
    else:
        print(json.dumps(fields))


if __name__=="__main__":
    main()
