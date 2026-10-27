"""Exercise the owning-export boundary for an otherwise word-only scoped record."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]


def emit(compiler, source, metadata, dest):
    return subprocess.run([compiler, source, HERE/'host-boundary.api', metadata, dest],
                          capture_output=True, text=True)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--compiler',type=Path,default=CORE/'.lake/build/bin/nativeOwn')
    parser.add_argument('--baseline',type=Path)
    args=parser.parse_args()
    source=HERE/'host-boundary.vive'
    with tempfile.TemporaryDirectory() as dirname:
        tmp=Path(dirname)
        metadata=tmp/'metadata'
        metadata.write_text('')
        rejected=emit(args.compiler,source,metadata,tmp/'scope')
        assert rejected.returncode==1 and 'scoped owner requires a live shared view' in rejected.stderr
        assert not (tmp/'scope').exists()
        ordinary=tmp/'ordinary.vive'
        ordinary.write_text(source.read_text().replace(' anchored HostRoot','').replace('HostPosition@view','HostPosition'))
        dest=tmp/'ordinary'
        compiled=emit(args.compiler,ordinary,metadata,dest)
        assert compiled.returncode==0,compiled.stderr
        files=sorted(p.name for p in dest.iterdir())
        if args.baseline:
            baseline=tmp/'baseline'
            control=emit(args.baseline,ordinary,metadata,baseline)
            assert control.returncode==0,control.stderr
            assert files==sorted(p.name for p in baseline.iterdir())
            assert all((dest/f).read_bytes()==(baseline/f).read_bytes() for f in files)
        for unit in dest.glob('*.c'):
            subprocess.run([os.getenv('CC','cc'),'-std=c11','-I',dest,'-I',CORE/'runtime',
                            '-c',unit,'-o',tmp/(unit.name+'.o')],check=True)
        print(json.dumps({'scoped_exit':rejected.returncode,'diagnostic':rejected.stderr.strip(),
                          'ordinary_files':files,'baseline_compared':args.baseline is not None,
                          'compiled_c_units':len(list(dest.glob('*.c')))}))


if __name__=='__main__':
    main()
