"""Link the measured native and stock bodies to the same isolated-operation timer."""
import argparse,json,os
from pathlib import Path
from check_words import HERE,CORE,run


def prepare(profile,issuer,out):
    out.mkdir();record=json.loads((profile/'qualification.json').read_text());cc=os.environ['CC'];flags=['-O3','-march=x86-64-v3','-std=c11'];entry='words_ascending';driver=out/'driver.o';body=out/'body.o';pad=out/'padding.o'
    run([cc,*flags,'-c',HERE/'clock_host.c','-o',driver]);run([cc,*flags,'-I',issuer/'runtime','-c',profile/(entry+'.c'),'-o',body]);assembly=out/'pad.S';assembly.write_text('.text\n.balign 64\n.fill 521,1,0x90\n.section .note.GNU-stack,"",@progbits\n');run([cc,'-c',assembly,'-o',pad]);cases=[('asc-65k',65536,0,1,0),('desc-65k',65536,0,1,1),('97-keys-65k',65536,0,1,2),('permuted-65k',65536,0,1,3),('near-65k',65536,0,1,4),('interior-permuted',65536,32768,1,3),('permuted-4k',4096,0,1,3)]
    layouts=['clock-first','clock-padded'];subjects={};bindings={};controls={};golds={}
    for role,obj in [('vive',body),('rust',profile/(entry+'.a'))]:
        (out/role).mkdir();addresses=set()
        for layout in layouts:
            name=role+'/'+layout;exe=out/name;parts=[driver,obj] if layout=='clock-first' else [pad,driver,obj];cmd=[cc,*flags,*parts,'-lm','-ldl','-pthread','-o',exe];run(cmd);symbol=next(line for line in run(['nm','-n',exe]).splitlines() if line.endswith(' T vive_sort_case'));addresses.add(symbol);subjects[name]=str(exe);bindings[name]=dict(link=list(map(str,cmd)),entry=symbol)
            for i,(label,*args) in enumerate(cases):
                digest,ns=map(int,run([exe,*map(str,args),'1']).split());assert ns>0;assert golds.setdefault(str(i),digest)==digest;controls[name+'/'+label]=[digest,ns]
        assert len(addresses)==2
    cfg=dict(candidate='vive',baselines=['rust'],layouts=layouts,labels=[r[0] for r in cases],case_sizes=[r[1] for r in cases],case_args=[r[1:] for r in cases],seed=676932,min_pilot_service_ns=30_000_000,stage='scoped-sort-clock',samples='scoped-sort-samples',region='Only sorting the selected initialized child. Input construction and reading every original output word are outside the measured interval.')
    for name,obj in [('clock-config',cfg),('subjects',subjects),('bindings',bindings),('digests',golds),('controls',controls),('profile',dict(subject_source=record['source'],preparation_source=run(['git','-C',CORE,'rev-parse','HEAD']).strip(),issuer=issuer.as_posix(),rust=run([os.environ['RUSTC'],'--version']).strip(),compiler=run([cc,'--version']).splitlines()[0]))]:(out/(name+'.json')).write_text(json.dumps(obj,indent=2)+'\n')
    print(len(controls),'source-bound controls',flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--profile',type=Path,required=True);p.add_argument('--issuer',type=Path,required=True);p.add_argument('--out',type=Path,required=True);a=p.parse_args();prepare(a.profile,a.issuer,a.out)
