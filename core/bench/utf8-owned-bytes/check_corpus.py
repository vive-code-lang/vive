"""Run the pinned validator corpus through a consuming String conversion and back."""
from pathlib import Path
import json
import os
import sys
from check import HERE,run

def verify(issuer,tapes,out):
    out.mkdir()
    rust=os.environ['RUSTC'];cc=os.environ['CC'];inputs=tapes/'corpus.bin'
    run([rust,'--edition=2021','-O',HERE.parent/'utf8/stock.rs','-o',out/'stock'])
    oracle=out/'oracle.bin'
    stock=run([out/'stock',inputs,oracle,out/'reference.tsv']).strip()
    source=HERE/'measure.vive'
    (out/'unit.c').write_text(run([issuer/'.lake/build/bin/nativeC','export',source,'measure_text','vive_text_transfer','--trust-foreign-module',source]))
    results={}
    for name,flags in [('release',['-O3']),('fatal',['-O2','-fsanitize=address,undefined','-fno-sanitize-recover=all'])]:
        exe=out/name
        run([cc,*flags,'-std=c11','-I',issuer/'runtime','-I',out,HERE/'corpus.c','-o',exe])
        results[name]=run([exe,inputs,oracle]).strip()
    assert results['release']==results['fatal']
    q=dict(source=run(['git','-C',HERE,'rev-parse','HEAD']).strip(),issuer=run(['git','-C',issuer,'rev-parse','HEAD']).strip(),
           rust=run([rust,'--version']).strip(),stock=stock,results=results,source_tape=str(inputs))
    (out/'qualification.json').write_text(json.dumps(q,indent=2)+'\n');print(q)
if __name__=='__main__':
    verify(*map(Path,sys.argv[1:]))
