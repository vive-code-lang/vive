"""Grade the deliberately changed carry source on every original ATI frame without scoring clocks."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent.parents[2]))
from reservation_products.images.vcr1_rows.intervention import altered_pixels


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--program',action='append',required=True,metavar='ROLE=RESIDENT')
    p.add_argument('--packets',type=Path,required=True)
    p.add_argument('--golden',type=Path,required=True)
    p.add_argument('--output',type=Path,required=True)
    args = p.parse_args()
    changed,difference = altered_pixels(args.golden.read_bytes())
    roles = {}
    for item in args.program:
        name,program = item.split('=',1)
        child = subprocess.run([program,'1',args.packets],capture_output=True,check=True)
        if child.stdout!=changed:
            raise ValueError(name+' did not reproduce the independent altered-carry pixels')
        roles[name] = {'complete_frames':128,'verified_pixel_bytes':len(changed),'changed_luma_samples':difference}
    args.output.write_text(json.dumps(roles,indent=2)+'\n')


if __name__=='__main__':
    main()
