"""Time native C export through unchanged callers and their full import graphs."""
import argparse
import subprocess
import sys
import time
from pathlib import Path

ROOT=Path(__file__).resolve().parents[4]
sys.path.insert(0,str(ROOT))
from benchmarks.studies.core.surface_lift.consumers import baseline

# Each pair is compiled through its normal entry with all file imports. The query body itself is unchanged.
ROOTS=[('core/std/ascii_signed.vive','ascii_signed'),('ports/defradb/natural_json/value_span.vive','json_value_span'),
       ('ports/ffmpeg/adpcm_ima.vive','decode_ima_wav_plane'),('ports/ffmpeg/av1_obu/payload.vive','av1_sequence_payload')]


def main():
    import json
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--work',required=True,type=Path)
    p.add_argument('--output',required=True,type=Path)
    p.add_argument('--base',default='2d03dfdce')
    p.add_argument('--rounds',default=7,type=int)
    a=p.parse_args();a.work.mkdir(parents=True,exist_ok=True)
    original=a.work/'base';baseline(a.base,original)
    result={}
    for path,name in ROOTS:
        result[name]={}
        for key,checkout in [('core',original),('surface',ROOT)]:
            args=[ROOT/'core/.lake/build/bin/nativeC','export',checkout/path,name,'vive_root']
            subprocess.run(args,check=True,stdout=subprocess.DEVNULL)
            times=[]
            for _ in range(a.rounds):
                start=time.perf_counter_ns();subprocess.run(args,check=True,stdout=subprocess.DEVNULL)
                times.append((time.perf_counter_ns()-start)/1e6)
            result[name][key]=times
    a.output.write_text(json.dumps(result,indent=2)+'\n')


if __name__=='__main__':
    main()
