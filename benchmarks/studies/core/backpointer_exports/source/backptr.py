"""Run the FFmpeg back-reference oracle on the ordinary sequential and production donors."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import time

HERE=Path(__file__).resolve().parent
CORE=HERE.parents[1]
PORT=CORE.parent/'ports/ffmpeg/avutil/backptr'
SPLIT=CORE/'bench/byte-windows/split-at.vive'


def main(args):
    args.out.mkdir()
    commands=(args.out/'commands.jsonl').open('x')
    def run(argv,**meta):
        argv=list(map(str,argv));start=time.time_ns()
        child=subprocess.Popen(argv,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True)
        affinity=sorted(os.sched_getaffinity(child.pid));out,err=child.communicate()
        print(json.dumps(dict(argv=argv,pid=child.pid,affinity=affinity,start_ns=start,end_ns=time.time_ns(),
                              status=child.returncode,stdout=out,stderr=err,**meta)),file=commands,flush=True)
        if child.returncode:raise RuntimeError((argv,out,err))
        return out
    table={}
    for name,compiler in [('parent',args.parent),('current',args.current)]:
        directory=args.out/name;directory.mkdir()
        for unit,path,proc in [('production',PORT/'backptr.vive','av_backptr'),
                               ('sequential',PORT/'controls.vive','av_backptr'),
                               ('adjacent',SPLIT,'swap_adjacent'),('gapped',SPLIT,'swap_after')]:
            source=run([compiler,'export',path,proc,'vive_'+proc],stage='export')
            (directory/(unit+'.c')).write_text(source)
            # Both sides use the same source basename for object-file comparison.
            obj=directory/(unit+'.o')
            run([args.cc,'-O3','-march=x86-64-v3','-I',CORE/'runtime','-c',directory/(unit+'.c'),'-o',obj],stage='object')
            table[name,unit]=(source,obj.read_bytes())
        for unit in ('production','sequential'):
            exe=directory/(unit+'-check')
            run([args.cc,'-O2','-std=c11','-fsanitize=address,undefined','-fno-sanitize-recover=all',
                 '-fno-omit-frame-pointer','-I',CORE/'runtime',directory/(unit+'.c'),directory/'adjacent.c',
                 directory/'gapped.c',PORT/'check.c',args.avutil,'-lm','-pthread','-o',exe],stage='instrument')
            print(name,unit,run([exe],stage='oracle').strip())
    with (args.out/'products.tsv').open('x') as f:
        print('unit\tsame_c\tsame_object\tparent_memmove_calls\tcurrent_memmove_calls',file=f)
        for unit in ('production','sequential','adjacent','gapped'):
            old,new=table['parent',unit],table['current',unit]
            print(unit,int(old[0]==new[0]),int(old[1]==new[1]),old[0].count('memmove('),new[0].count('memmove('),sep='\t',file=f)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for key in ('parent','current','avutil','out'):p.add_argument('--'+key,type=Path,required=True)
    p.add_argument('--cc',default='gcc-13')
    main(p.parse_args())
