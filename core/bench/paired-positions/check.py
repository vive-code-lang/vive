"""Exercise two exact view roles through packing, moves, calls and both exits."""
import argparse
import itertools
import json
import os
from pathlib import Path
import subprocess as sp
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
SOURCE = HERE/'walk.vive'
BIN = CORE/'.lake/build/bin'
MASK = (1<<64)-1


def static_cases(tmp):
    src = SOURCE.read_text()
    early = '''
proc early in left:PairRow right:PairRow ok = err =
  locals a:ref<PairRow> b:ref<PairRow> pair:PairPos@a&b
  ref.local a left
  ref.local b right
  call pair_open a b pair else empty
  drop pair
empty:
  drop a
  drop b
  return ok
end
'''
    cases = {
        'pack-swap': (src.replace('PairPos(RowPos(0), 7, move left)','PairPos(move left, 7, RowPos(0))'),'paired field belongs'),
        'unpack-swap': (src+'''
fn wrong_unpack a b:&PairRow take pos:PairPos@a&b
  let left:RowPos@a
  let right:RowPos@b
  unpack pos left marker right
  drop(left, right)
''','paired field belongs'),
        'move-swap': (src.replace('moved:PairPos@a&b','moved:PairPos@b&a'),'different ordered pair'),
        'call-swap': (src.replace('pair_next(a, b, edit moved, 0)','pair_next(b, a, edit moved, 0)'),'different ordered pair'),
        'lost-root': (src.replace('-> pos:PairPos@a&b','-> pos:PairPos@a'),'both exact views'),
        'weaken-position': (src.replace('-> pos:PairPos@a&b','-> pos:PairPos@a|b'),'both exact views'),
        'weaken-item': (src.replace('item:&word@a|b','item:&word@a'),"must derive from 'a'"),
        'ref-pair': (src.replace('item:&word@a|b','item:&word@a&b'),'requires a paired position'),
        'unknown-second': (src.replace('-> pos:PairPos@a&b','-> pos:PairPos@a&other'),'unknown scoped view'),
        'duplicate-role': (src.replace('paired left right','paired left left'),"'PairPos.left' is named twice"),
        'nonscoped-role': (src.replace('paired left right','paired marker right'),
                           "'PairPos.marker' has type 'word' with no single scoped root"),
        'missing-role': (src.replace('paired left right','paired absent right'),"Unknown field 'PairPos.absent'"),
        'mutable-role': (src.replace('RowPos anchored PairRow','RowPos anchored mutbytes'),
                         "'PairPos.left' borrows mutable bytes and cannot be paired"),
        'stored': (src+'\nrecord Leak value:PairPos\n','cannot be stored or used as a type argument'),
        'return-swap': (src+'''
proc wrong in a:ref<PairRow> b:ref<PairRow> pos:PairPos@a&b out?:PairPos@b&a ok a b err a b out
  move pos out
  return err
end
''','different ordered pair'),
    }
    for root in ('a','b'):
        cases['drop-'+root] = (src+early.replace('  drop pair',f'  drop {root}\n  drop pair'),
                                'has a live read span or reference')
    control=tmp/'control.vive'
    control.write_text(src+early)
    sp.run([BIN/'vive','check',control],check=True)
    for label,(code,reason) in cases.items():
        path=tmp/(label+'.vive');path.write_text(code)
        p=sp.run([BIN/'vive','check',path],capture_output=True,text=True)
        assert p.returncode==1 and reason in p.stderr,(label,p.stderr)
    for within in (False,True):
        args=['--within'] if within else []
        interface=json.loads(sp.check_output(['lake','env','lean','--run','tools/declarations.lean','--',*args,SOURCE],cwd=CORE))
        pair=next(r for r in interface['nominals'] if r['name']=='PairPos')
        assert [t['name'] for t in pair['pairedRoots']]==['PairRow','PairRow'] and pair['constructible']==within
        assert pair.get('pairedFields')==(['left','right'] if within else None)
        advance=next(r for r in interface['procedures'] if r['name']=='pair_next')
        pos=advance['formals'][2];member=advance['formals'][-1]
        assert pos['pairedFrom']==['a','b'] and pos['loanFrom'] is None and 'loanFromAny' not in pos
        assert member['loanFromAny']==['a','b'] and 'pairedFrom' not in member
    metadata, api = tmp/'metadata', tmp/'host.api'
    metadata.write_text('')
    api.write_text('type Pair pair_open pos\n')
    export = sp.run([BIN/'nativeOwn',SOURCE,api,metadata,tmp/'host'],capture_output=True,text=True)
    assert export.returncode==1 and 'scoped owner requires a live shared view' in export.stderr
    return len(cases)


def expected(x,y,count,pattern,alias):
    values=[[x,(x+1)&MASK],[y,(y+1)&MASK]] if not alias else [[x,(x+1)&MASK]]*2
    pos=[1,0]
    h=7
    for i in range(count):
        k=pattern>>i&1
        if pos[k]<2:
            v=values[k][pos[k]];pos[k]+=1
        else:
            v=0
        h=(h*33+v)&MASK
    return (h*33+x)&MASK


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--sanitize',action='store_true')
    opts=p.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        tmp=Path(directory)
        rejects=static_cases(tmp)
        (tmp/'unit.c').write_bytes(sp.check_output([BIN/'nativeC','export',SOURCE,'pair_run','vive_pair']))
        host=tmp/'host.c'
        host.write_text('#include <inttypes.h>\n#include <stdio.h>\n#include "unit.c"\n'
                        'int main(void){uint64_t x[5],out;while(scanf("%" SCNu64,x)==1){'
                        'for(int i=1;i<5;i++)if(scanf("%" SCNu64,x+i)!=1)return 2;'
                        'if(!vive_pair(x[0],x[1],x[2],x[3],x[4],&out))return 3;'
                        'printf("%" PRIu64 "\\n",out);}}')
        flags=['-fsanitize=address,undefined','-fno-sanitize-recover=all'] if opts.sanitize else []
        exe=tmp/'pair'
        sp.run([os.getenv('CC','cc'),'-O2','-std=c11',*flags,'-I',CORE/'runtime',host,'-o',exe],check=True)
        cases=[(x,y,n,mask,a) for x,y in ((11,21),(33,33),(MASK,0)) for n,mask,a in
               itertools.product((0,1,2,4,7),(0,1,3,6,27,85,127),range(2))]
        raw=''.join(' '.join(map(str,c))+'\n' for c in cases)
        for i,(case,val) in enumerate(zip(cases,sp.check_output([exe],input=raw,text=True).splitlines(),strict=True)):
            want=expected(*case)
            assert int(val)==want,(case,val,want)
            if i%17==0:
                ref=sp.check_output([BIN/'nativeC','reference',SOURCE,'pair_run',*map(str,case)])
                assert json.loads(ref)==dict(status='ok',result=want)
    print(f'{len(cases)} alternating independent/aliased positions, {rejects} rejected substitutions, public and lexical metadata')


if __name__=='__main__':
    main()
