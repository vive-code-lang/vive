"""Bind a cached-key elapsed comparison to the original qualified owning library."""
import argparse
import json
import os
from pathlib import Path
import subprocess

from check_words import CORE,HERE,run


CASES=[
    ('sorted-65k',65536,0,0,0),('reverse-65k',65536,0,0,1),
    ('97-keys-65k',65536,0,0,2),('shuffled-65k',65536,0,0,3),
    ('rising-falling-65k',65536,0,0,4),('interior-shuffle-desc',65536,32768,1,3),
    ('shuffled-4k',4096,0,0,3),
]


def prepare(issued,out):
    out.mkdir()
    cc,rust=os.environ['CC'],os.environ['RUSTC']
    version=run([rust,'--version']).strip()
    assert version.startswith('rustc 1.88.0 ')
    provider=json.loads((issued/'qualification.json').read_text())
    flags=['-O3','-march=x86-64-v3','-std=c11']
    driver,pad=out/'driver.o',out/'pad.o'
    run([cc,*flags,'-c',HERE/'clock_host.c','-o',driver])
    assembly=out/'pad.S';assembly.write_text('.text\n.balign 64\n.fill 521,1,0x90\n.section .note.GNU-stack,"",@progbits\n')
    run([cc,'-c',assembly,'-o',pad])
    subjects,controls,bindings,golds={},{},{},{}
    for arm in ('rust','vive'):
        body=out/(arm+'.a')
        args=['--cfg','vive_clock'] if arm=='vive' else []
        subprocess.run([rust,'--edition=2024','-O','-Ctarget-cpu=x86-64-v3','--crate-type=staticlib',
                        *args,HERE/'cached_clock.rs','-o',body],check=True,
                       env=dict(os.environ,VIVE_HOST_OWNED_API=str(issued/'api.rs')))
        add=[issued/'release/libvive_host_owned.a'] if arm=='vive' else []
        addresses=set()
        for layout in ('clock-first','clock-padded'):
            key=arm+'/'+layout
            exe=out/key;exe.parent.mkdir(exist_ok=True)
            link=[cc,*flags,*([pad] if layout=='clock-padded' else []),driver,body,*add,
                  '-lm','-ldl','-pthread','-o',exe]
            run(link)
            symbol=next(line for line in run(['nm','-n',exe]).splitlines() if line.endswith(' T vive_sort_case'))
            addresses.add(symbol.split()[0]);subjects[key]=str(exe)
            bindings[key]=dict(link=list(map(str,link)),entry=symbol)
            for index,(label,*fields) in enumerate(CASES):
                answer=list(map(int,run([exe,*map(str,fields),"1"]).split()))
                assert answer[1]>0 and golds.setdefault(str(index),answer[0])==answer[0]
                controls[key+'/'+label]=answer
        assert len(addresses)==2,addresses
    config=dict(candidate='vive',baselines=['rust'],layouts=['clock-first','clock-padded'],labels=[r[0] for r in CASES],
                case_sizes=[r[1] for r in CASES],case_args=[r[1:] for r in CASES],seed=725046,
                stage='cached-key-clock',samples='cached-key-samples',min_pilot_service_ns=30000000,
                region='Only the owning cached sort of the initialized suffix; full order checked after every call.')
    profile=dict(subject_source=provider['source'],preparation_source=run(['git','-C',CORE,'rev-parse','HEAD']).strip(),
                 native_provider=str(issued/'release/libvive_host_owned.a'),geometry=provider['geometry'],rust=version,
                 compiler=run([cc,'--version']).splitlines()[0])
    for name,value in [('clock-config',config),('subjects',subjects),('bindings',bindings),('controls',controls),
                       ('digests',golds),('profile',profile)]:
        (out/(name+'.json')).write_text(json.dumps(value,indent=2)+'\n')
    print(json.dumps(dict(**profile,preflights=len(controls))),flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--issued',type=Path,required=True);p.add_argument('--out',type=Path,required=True)
    args=p.parse_args();prepare(args.issued,args.out)
