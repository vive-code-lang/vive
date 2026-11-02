"""Sum the four original resident plane clocks with equal tape repetition counts."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys


def main():
    action,program,media,manifest,repeat=sys.argv[1:]
    rows=json.loads(Path(manifest).read_text())["inputs_by_shape"]
    fields=dict(operation_ns=0,operation_cpu_ns=0,frames=0,samples=0,digest=0)
    for name in ("l0","l5","l12","l8"):
        shape=rows[name]
        base=Path(media)/name
        args=[base/"batch",base/"streaminfo",shape["format"]]
        if action=="qualify":
            pcm=subprocess.check_output([program,"pcm",*args,"1"])
            if hashlib.sha256(pcm).hexdigest()!=shape["pcm_sha256"]:
                raise ValueError("weighted FLAC playback differs")
            sys.stdout.buffer.write(pcm)
        else:
            row=json.loads(subprocess.check_output([program,"time",*args,repeat]))
            for key in ("frames","samples","digest"):
                if row[key]!=shape[key]*int(repeat):
                    raise ValueError("weighted FLAC playback is incomplete")
            for key in fields:
                fields[key]+=row[key]
    if action=="measure":
        print(json.dumps(fields))


if __name__=="__main__":
    main()
