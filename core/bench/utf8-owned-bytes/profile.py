"""Count conversion and edit regions separately, including earlier raw validation."""
from pathlib import Path
import json
import os
import re
import subprocess
import sys
from check import run,HERE

def measure(issuer,baseline,out):
    out.mkdir()
    cc,rust=os.environ['CC'],os.environ['RUSTC']
    bins=issuer/'.lake/build/bin';objects=[]
    for label,name,entry,symbol in [('owned','measure.vive','measure_text','vive_text'),('raw','raw.vive','measure_raw','vive_raw_now'),('before','raw.vive','measure_raw','vive_raw_before')]:
        source=HERE/name
        if label=='before':
            source=out/'earlier.vive'
            relative=os.path.relpath(baseline/'core/std/utf8.vive',out)
            source.write_text((HERE/name).read_text().replace('../../std/utf8.vive',relative))
        unit=out/(label+'.c')
        unit.write_text(run([bins/'nativeC','export',source,entry,symbol,'--trust-foreign-module',source]))
        obj=out/(label+'.o');run([cc,'-O3','-march=x86-64-v3','-std=c11','-I',issuer/'runtime','-c',unit,'-o',obj]);objects.append(obj)
    meter=out/'meter.o';run([cc,'-O3','-march=x86-64-v3','-std=c11','-c',HERE/'meter.c','-o',meter])
    run(['ar','rcs',out/'libtext.a',*objects,meter])
    exe=out/'run'
    run([rust,'--edition=2021','-C','opt-level=3','-C','target-cpu=x86-64-v3',HERE/'measure.rs','-L',out,'-l','static=text','-o',exe])
    rows=[]
    for n in (0,4096,65536):
        for shape in (('ascii',) if n==0 else ('ascii','two','mixed','invalid-last','invalid-first','truncated')):
            for action in (range(6) if shape in ('ascii','mixed') else (0,5)):
                if shape in ('two',) and action==5 and n==0:continue
                outcomes=set();row=dict(n=n,shape=shape,action=['from-bytes','into-bytes','truncate','pop','clear','raw-scan'][action])
                arms=('vive','rust','previous') if action==5 else ('vive','rust')
                for arm in arms:
                    stem=f'{n}-{shape}-{action}-{arm}'
                    raw=out/(stem+'.callgrind')
                    q=subprocess.run(['valgrind','--tool=callgrind','--instr-atstart=no','--callgrind-out-file='+str(raw),exe,arm,str(n),shape,str(action)],capture_output=True,text=True,check=True)
                    (out/(stem+'.stdout')).write_text(q.stdout);(out/(stem+'.stderr')).write_text(q.stderr)
                    row[arm]=int(re.search(r'^totals: (\d+)',raw.read_text(),re.M)[1])
                    outcomes.add(q.stdout.strip())
                assert len(outcomes)==1,(row,outcomes)
                row['frame']=outcomes.pop();rows.append(row)
    q=dict(source=run(['git','-C',HERE,'rev-parse','HEAD']).strip(),issuer=run(['git','-C',issuer,'rev-parse','HEAD']).strip(),baseline=run(['git','-C',baseline,'rev-parse','HEAD']).strip(),
           previous_validator=run(['git','-C',baseline,'rev-parse','HEAD:core/std/utf8.vive']).strip(),rust=run([rust,'--version']).strip(),
           metric='x86-64-v3 Callgrind guest instructions inside the selected operation; excludes constructing the byte owner, copying out the result, and destruction',rows=rows)
    (out/'qualification.json').write_text(json.dumps(q,indent=2)+'\n');print(len(rows),q['source'])
if __name__=='__main__':
    measure(*map(Path,sys.argv[1:]))
