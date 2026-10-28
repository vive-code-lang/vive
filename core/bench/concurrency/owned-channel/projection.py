"""Repeat the generated-C field projection experiment on the two measured send wrappers."""
import argparse
from pathlib import Path
import re, subprocess, json

parser = argparse.ArgumentParser()
parser.add_argument('work', type=Path)
parser.add_argument('--footprint', type=Path, required=True)
parser.add_argument('--cohort', type=Path, required=True)
parser.add_argument('--clang', default='/usr/bin/clang-18')
args = parser.parse_args()
CASE = Path(__file__).resolve().parent
CORE = CASE.parents[2]
SOURCE = (args.footprint / 'typed/generated.c').read_text()
CC = args.clang
OUT = args.work.resolve()
OUT.mkdir(parents=True, exist_ok=True)
rows, commands = [], []

def run(argv,cwd):
    argv=list(map(str,argv))
    with subprocess.Popen(argv,cwd=cwd,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True) as p:
        out,err=p.communicate(timeout=45)
        commands.append([p.pid,p.returncode,str(cwd),argv]);(OUT/'commands.json').write_text(json.dumps(commands,indent=2)+'\n')
    if p.returncode: raise RuntimeError((argv,err))
    return out

def once(body,old,new):
    assert body.count(old)==1,(old,body)
    return body.replace(old,new)

def rewrite(body,sender,payload):
    if payload:
        body=once(body,'  vv_buffer s5;\n','')
        body=once(body,'L1: s5 = (*a1).f0; goto L2;','L1: goto L2;')
        body=once(body,'&s5, &(*a2)','&((*a1).f0), &(*a2)')
        body=once(body,'L6: (*a1).f0 = s5; goto L7;','L6: goto L7;')
    if sender:
        body=once(body,'  vv_type_1 s4;\n','')
        body=once(body,'L0: s4 = (*a0).f0; goto L1;','L0: goto L1;')
        body=once(body,'vv_p_8(&s4,','vv_p_8(&((*a0).f0),')
        body=once(body,'(*a3).f0 = s4;','(*a3).f0 = (*a0).f0;')
        body=once(body,'L5: (*a0).f0 = s4; goto L6;','L5: goto L6;')
    return body

for mode,tx,msg in [('original',False,False),('sender',True,False),('message',False,True),('both',True,True)]:
    d=OUT/mode; d.mkdir(exist_ok=True)
    code=SOURCE
    for name in ('vv_p_7','vv_p_12'):
        pattern=rf'static inline bool {name}\([^\n]*\) \{{\n.*?\n\}}'
        hit=list(re.finditer(pattern,code,re.S)); assert len(hit)==1
        code=code[:hit[0].start()]+rewrite(hit[0].group(),tx,msg)+code[hit[0].end():]
    (d/'generated.c').write_text(code)
    for opt in ['O3','Oz']:
        obj=opt+'.o'; run([CC,'-'+opt,'-std=c11','-pthread','-ffunction-sections','-fdata-sections','-I',CORE/'runtime','-c','generated.c','-o',obj],d)
        size=run(['size','-A',obj],d); (d/(obj+'.sections')).write_text(size)
        nm=run(['nm','-S','--size-sort',obj],d); (d/(obj+'.nm')).write_text(nm)
        root=next(int(l.split()[1],16) for l in nm.splitlines() if l.endswith(' vive_protocol'))
        worker=next(int(l.split()[1],16) for l in nm.splitlines() if l.endswith(' vv_p_0_joined_1'))
        text_bytes=sum(int(l.split()[1]) for l in size.splitlines() if l.startswith('.text'))
        rows.append((mode,opt,text_bytes,root,worker))
    cohort=args.cohort.resolve(); units=[cohort/(n+'.c') for n in ['probe','receiver_gone','exchange','burst','outcomes','nested']]
    run([CC,'-O3','-std=c11','-pthread','-I',CORE/'runtime','-include',CASE/'audit.h',*units,'generated.c',CORE/'runtime/owned_channel.c',CASE/'host.c',*['-Wl,--wrap='+w for w in ['vv_owned_channel_send','vv_owned_channel_receive','pthread_create','pthread_join']],'-o','audit'],d)
    (d/'audit.out').write_text(run([d/'audit'],d))
table='mode\toptimization\ttext\troot\tproducer\n'+''.join('\t'.join(map(str,x))+'\n' for x in rows)
(OUT/'results.tsv').write_text(table);print(table)
