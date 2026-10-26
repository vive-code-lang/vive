"""Reuse the published public-client oracle against the selected ec916ed transcode source."""
import argparse
import importlib.util
from pathlib import Path
import shutil
import types

HERE=Path(__file__).resolve().parent
SOURCE='ec916ed56dcd8faad5920516d78eea90596f03a7'
COMPILER='7e197016083eb22b794435c5b4e8b0676f7a4a2e'
CONTROL='proposed-acquire-consume'

def replay(args):
    published=args.repo/'ports/ffmpeg/results/transcode/ergonomics'
    spec=importlib.util.spec_from_file_location('published_transcode_oracle',published/'replay.py')
    oracle=importlib.util.module_from_spec(spec);spec.loader.exec_module(oracle)
    # Supply the delta against the selected published interface. Keep the same fixture/oracle version.
    inputs=args.work/'oracle-input';(inputs/'research').mkdir(parents=True)
    shutil.copyfile(HERE/'transcode-bindings.patch',inputs/'research'/(CONTROL+'.patch'))
    shutil.copyfile(published/'research/lower.py',inputs/'research/lower.py')
    shutil.copyfile(published/'Interfaces.lean',inputs/'Interfaces.lean')
    oracle.HERE=inputs
    oracle.SOURCE=SOURCE
    oracle.COMPILER=COMPILER
    oracle.main(types.SimpleNamespace(**vars(args),control=CONTROL,checker=args.native_c.with_name('vive'),cc='cc'))
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('repo','work','native-c','lean','stock-build','hybrid-build'):
        p.add_argument('--'+name,type=Path,required=True)
    p.add_argument('--jobs',type=int,default=2)
    args=p.parse_args()
    for name,value in vars(args).copy().items():
        if isinstance(value,Path):setattr(args,name,value.resolve())
    replay(args)
