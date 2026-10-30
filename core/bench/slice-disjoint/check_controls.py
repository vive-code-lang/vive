"""Exercise siblings and reject live overlapping loans across all language entry points."""
from pathlib import Path
import json
import os
import subprocess
import sys
from check import run

HERE=Path(__file__).resolve().parent
FIXTURES=HERE.parents[1]/'examples/checked-range-pairs'

def verify(issuer,out):
    out.mkdir()
    bins=issuer/'.lake/build/bin'
    actual={}
    for filename,entry,inputs,expected in [('words','pair_case',[0],145321),('words','pair_case',[1],145321),
                                           ('borrowed-sibling','sibling_ranges',[],34121)]:
        src=FIXTURES/(filename+'.vive')
        run([bins/'vive','check',src])
        observed=json.loads(run([bins/'nativeC','reference',src,entry,*map(str,inputs)]))
        assert observed==dict(status='ok',result=expected),(filename,observed)
        unit=out/(filename+'.c')
        unit.write_text(run([bins/'nativeC','export',src,entry,'vive_case']))
        driver=out/(filename+'-main.c')
        arguments=''.join(str(i)+', ' for i in inputs)
        driver.write_text('#include <stdio.h>\n#include "'+unit.name+'"\nint main(void) { uint64_t r=0; if (!vive_case('+arguments+'&r)) return 1; printf("%llu\\n", (unsigned long long)r); }\n')
        for name,flags in [('release',['-O3']),('fatal',['-O2','-fsanitize=address,undefined','-fno-sanitize-recover=all'])]:
            exe=out/(filename+'-'+name)
            run([os.environ['CC'],*flags,'-std=c11','-I',issuer/'runtime',driver,'-o',exe])
            assert int(run([exe]))==expected
        actual[filename+str(inputs)]=observed
    for filename,entry,reason in [('overlapping-view','sibling_ranges','live read span or reference'),
                                  ('escaping-child','attempt','must stay in its parameter on both exits')]:
        src=FIXTURES/(filename+'.vive')
        for tool,args in [('check',[bins/'vive','check',src]),('reference',[bins/'nativeC','reference',src,entry]),
                          ('export',[bins/'nativeC','export',src,entry,'bad'])]:
            trial=subprocess.run(args,capture_output=True,text=True)
            assert trial.returncode==1 and reason in trial.stderr,(filename,tool,trial.stderr)
            actual[filename+'/'+tool]=trial.stderr.strip()
    (out/'qualification.json').write_text(json.dumps(actual,indent=2)+'\n')
    print(actual)

if __name__=='__main__':
    verify(*map(Path,sys.argv[1:]))
