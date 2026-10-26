"""Run registered upstream integer and nearest-neighbor FATE cases and verify each receipt."""
import argparse
import json
import os
from pathlib import Path
import subprocess


def selected(target):
    names=subprocess.check_output(['make','-s','fate-list'],cwd=target,text=True).splitlines()
    return sorted(n for n in names if n.startswith('fate-swr-resample') and
                  ('-s16p-' in n or '-s32p-' in n or 'resample_nn-fltp-' in n))


def run_targets(target,names,jobs,out,env=None):
    with out.open('w') as log:
        subprocess.run(['make',f'-j{jobs}',*names],cwd=target,env=env,stdout=log,stderr=subprocess.STDOUT,check=True)
    for name in names:
        case=name.removeprefix('fate-')
        receipt=(target/'tests/data/fate'/(case+'.rep')).read_text()
        if not receipt.startswith(case+':0:'):
            raise AssertionError((name,receipt))


def check(build,jobs):
    work=build/'evidence'/'fate';work.mkdir(parents=True,exist_ok=True)
    names=selected(build/'stock');assert names and names==selected(build/'vive')
    for mode in ('stock','vive'):
        run_targets(build/mode,names,jobs,work/(mode+'.log'))
    measured={}
    cases=['fate-swr-resample-s16p-44100-48000','fate-swr-resample-s32p-48000-44100',
           'fate-swr-resample_lin-s16p-48000-44100','fate-swr-resample_nn-s16p-8000-44100',
           'fate-swr-resample_nn-fltp-8000-44100']
    for case in cases:
        assert case in names
        fir=work/(case+'.fir');point=work/(case+'.point');fir.unlink(missing_ok=True);point.unlink(missing_ok=True)
        run_targets(build/'observed',[case],1,work/(case+'.log'),{**os.environ,'VIVE_SWR_TRACE':str(fir),'VIVE_SWR_POINT_TRACE':str(point)})
        rows=[list(map(int,line.split())) for line in fir.read_text().splitlines()] if fir.exists() else []
        pts=[list(map(int,line.split())) for line in point.read_text().splitlines()] if point.exists() else []
        assert (rows or pts) and all(r[12] for r in rows) and all(r[8] for r in pts)
        measured[case]={'fir_common':sum(not r[10] for r in rows),'fir_interpolated':sum(r[10] for r in rows),'point':len(pts)}
    assert any(v['fir_interpolated'] for v in measured.values()) and any(v['point'] for v in measured.values())
    return {'ffmpeg':'239f2c733de417201d7ad3b3b8b0d9b63285b2b1','matched_targets':len(names),
            'stock_passed':len(names),'vive_passed':len(names),'targets':names,'observed':measured}


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--build',type=Path,required=True);cli.add_argument('--results',type=Path);cli.add_argument('-j',type=int,default=4)
    a=cli.parse_args(); result=check(a.build.resolve(),a.j); value=json.dumps(result,indent=2)+'\n'
    if a.results: a.results.write_text(value)
    print(value)
