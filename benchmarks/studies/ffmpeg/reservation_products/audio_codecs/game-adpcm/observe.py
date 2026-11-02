"""Verify the entire registered decoder output and report its own wall and CPU clocks."""
import json
from pathlib import Path
import subprocess
import sys


def main():
    action,program,kind,channels,repeat,tape,expected,destination,frame_count,expected_sum=sys.argv[1:]
    ref=Path(expected).read_bytes()
    command=[program,"adpcm_ima_"+kind,channels,"85","0"]
    if action=="qualify":
        subprocess.run([*command,"1",tape,destination],stdout=subprocess.DEVNULL,check=True)
        if Path(destination).read_bytes()!=ref:
            raise ValueError("registered game ADPCM PCM differs from its reference")
        sys.stdout.buffer.write(ref)
        return
    data=subprocess.check_output([*command,repeat,tape,"-"])
    wall,cpu,frames,samples,digest=map(int,data.split())
    if frames!=int(frame_count)*int(repeat) or samples*2!=len(ref)*int(repeat) or digest!=int(expected_sum)*int(repeat):
        raise ValueError("incomplete registered game ADPCM playback")
    print(json.dumps({"operation_ns":wall,"operation_cpu_ns":cpu,"frames":frames,"samples":samples,"digest":digest}))


if __name__=="__main__":
    main()
