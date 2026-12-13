"""Check all possible loan origins across successful and refused exits."""
from pathlib import Path
import argparse
import itertools
import json
import os
import subprocess as sp
import struct
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
BINS = CORE/'.lake/build/bin'


def rejected(tmp, name, source, reason):
    path = tmp/(name+'.vive')
    path.write_text(source)
    p = sp.run([BINS/'vive', 'check', path], text=True, capture_output=True)
    assert p.returncode == 1 and reason in p.stderr, (name, p.stderr)


def host_boundary(tmp):
    owners = CORE/'examples/host_owned/owners.vive'
    source = tmp/'host.vive'
    choose = (f'pub import "{os.path.relpath(owners,tmp)}" (HostValue as Item, queue_front, queue_new as create, queue_push)\n'
              'import std.owned_deque (Deque)\n'
              'pub proc choose_host in q:ref<Deque<Item>> other:ref<Deque<Item>> side:word item?:ref<Item>@q|other ok = item err =\n'
              '  eq side 0 -> left right\nleft:\n  call queue_front q item ?\n  return ok\n'
              'right:\n  call queue_front other item ?\n  return ok\nend\n')
    source.write_text(choose)
    provider = tmp/'provider.o'
    sp.run([os.getenv('RUSTC','rustc'),'--edition=2024','-O','--crate-type=lib','--emit=obj',
            owners.parent/'provider.rs','-o',provider],check=True)
    geom = tmp/'geometry.bin'
    sp.run(['objcopy','--dump-section',f'.vive_host_geometry={geom}',provider],check=True)
    size, align = struct.unpack('<QQ',geom.read_bytes())
    meta = tmp/'metadata.txt'
    meta.write_text(f'HostValue {owners} host_owned_example::Value {size} {align} vive_example_drop_value\n')
    api = tmp/'host.api'
    api.write_text('type Value queue_push item\ntype Queue create queue\nmethod Queue choose choose_host q\n')
    rejected = sp.run([BINS/'nativeOwn',source,api,meta,tmp/'rejected-host'],capture_output=True,text=True)
    assert rejected.returncode==1 and 'returned loan must derive from the shared receiver' in rejected.stderr, rejected.stderr
    source.write_text(choose.replace('@q|other','@q').replace('call queue_front other item','call queue_front q item'))
    sp.run([BINS/'nativeOwn',source,api,meta,tmp/'one-host'],check=True)


def scalar_native(tmp, source, proc, arity, flags):
    unit = tmp/(proc+'.c')
    unit.write_bytes(sp.check_output([BINS/'nativeC','export',source,proc,'vive_probe']))
    args = ', '.join(f'x[{i}]' for i in range(arity))
    host = tmp/(proc+'_host.c')
    host.write_text(f'''#include <stdio.h>
#include <inttypes.h>
#include "{unit.name}"
int main(void) {{
    uint64_t x[{arity}];
    while (scanf("%" SCNu64, x) == 1) {{
        for (int i=1; i<{arity}; ++i)
            if (scanf("%" SCNu64, x+i) != 1) return 2;
        uint64_t value = 0;
        int ok = vive_probe({args}, &value);
        printf("%d %" PRIu64 "\\n", ok, value);
    }}
}}
''')
    exe = tmp/proc
    sp.run([os.getenv('CC','cc'),'-std=c11','-O2',*flags,'-I',CORE/'runtime',host,'-o',exe],check=True)
    return exe


def outputs(binary, cases):
    data = ''.join(' '.join(map(str,case))+'\n' for case in cases)
    return [tuple(map(int,line.split())) for line in sp.check_output([binary],input=data,text=True).splitlines()]


def ordered_union(tmp, flags):
    source = HERE/'ordered.vive'
    exe = scalar_native(tmp, source, 'ordered_min', 5, flags)
    rust = tmp/'union'
    sp.run([os.getenv('RUSTC','rustc'),'--edition=2024','-O',HERE/'union.rs','-o',rust],check=True)
    bases = [(3,3),(3,5),(7,2),(2**64-3,2**64-1)]
    cases = [(n,m,x,y,alias) for n,m in itertools.product((0,1,9,37),repeat=2)
             for x,y in bases for alias in (0,1)]
    for i,(case,actual,stock) in enumerate(zip(cases,outputs(exe,cases),outputs(rust,cases),strict=True)):
        n,m,x,y,alias = case
        left = {(x+j)%(1<<64) for j in range(n)}
        other = left if alias else {(y+j)%(1<<64) for j in range(m)}
        keys = left | other
        value = min(keys) if keys else 0
        assert actual == (int(bool(keys)),value) == stock[:2], (case,actual,stock)
        assert stock[2] == (0 if not keys else 1 if value in left else 2), (case,stock)
        if i % 13 == 0:
            result=json.loads(sp.check_output([BINS/'nativeC','reference',source,'ordered_min',*map(str,case)]))
            expected={'status':'ok','result':value} if keys else {'status':'err','result':None}
            assert result==expected, (case,result,expected)
    return len(cases)


def joined_inputs(tmp, flags):
    source = HERE/'joins.vive'
    text = source.read_text()
    for name in ('choose.vive','slices.vive'):
        text = text.replace(f'"{name}"', f'"{os.path.relpath(HERE/name,tmp)}"')
    rejected(tmp, 'join-narrow', text.replace('@a|b|c','@a|b'), "must derive from 'a|b'")
    rejected(tmp, 'slice-narrow', text.replace('item?:ref<word>@a|b','item?:ref<word>@a'),
             "must derive from 'a'")
    rejected(tmp, 'join-vacant', text.replace('  ref.field selected c item','  jump read'),
             "'selected'")
    exe = scalar_native(tmp,source,'read_join',4,flags)
    cases = [(x,y,z,side) for x,y,z in [(11,22,33),(0,0,0),(0,1<<63,2**64-1)]
             for side in (0,1,2,3,2**64-1)]
    for case,row in zip(cases, outputs(exe,cases),strict=True):
        x,y,z,side = case
        want = x if side==0 else y if side==1 else z
        assert row == (1,want)
        ref = sp.check_output([BINS/'nativeC','reference',source,'read_join',*map(str,case)])
        assert json.loads(ref)==dict(status='ok',result=want)
    return len(cases)


def slice_inputs(tmp, flags):
    source = HERE/'joins.vive'
    exe = scalar_native(tmp,source,'read_windows',5,flags)
    limit = (1<<64)-1
    cases = [(x,y,side,arg,joined) for x,y in [(0,0),(11,29),(limit,0)]
             for side in (0,1,limit) for arg in (0,1,2,3,limit) for joined in (0,1)]
    for i,(case,row) in enumerate(zip(cases,outputs(exe,cases),strict=True)):
        x,y,side,arg,joined = case
        base = y if side else x
        ok = arg < 2 if not joined else 0 < arg <= 2
        value = (base + (0 if joined else arg)) & limit if ok else 0
        assert row == (ok,value), (case,row)
        if i % 11 == 0:
            ref = sp.check_output([BINS/'nativeC','reference',source,'read_windows',*map(str,case)])
            assert json.loads(ref)==dict(status='ok' if ok else 'err',result=value if ok else None)
    return len(cases)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--sanitize', action='store_true')
    opts = p.parse_args()
    source = HERE/'choose.vive'
    text = source.read_text()
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        for root in ('a','b'):
            rejected(tmp, 'drop-'+root, text.replace('  ref.word result item',
                     f'  drop {root}\n  ref.word result item'), 'has a live read span or reference')
        rejected(tmp, 'narrow', text.replace('item?:ref<word>@a|b) ok = item', 'item?:ref<word>@a) ok = item'),
                 "must derive from 'a'")
        rejected(tmp, 'unlisted', text.replace('proc choose_inner(a:ref<OriginBox>, b:ref<OriginBox>, side:',
                 'proc choose_inner(a:ref<OriginBox>, b:ref<OriginBox>, c:ref<OriginBox>, side:').replace(
                 'ref.field inner b item', 'ref.field inner c item').split('# The intermediate')[0],
                 "must derive from 'a|b'")
        rejected(tmp, 'unknown', text.replace('inner?:ref<OriginItem>@a|b','inner?:ref<OriginItem>@a|missing'),
                 "unknown borrow source 'missing'")
        rejected(tmp, 'scoped', 'record Owner k:word\n'
                 'opaque record Cursor anchored Owner i:word\n'
                 'proc fake in a:ref<Owner> b:ref<Owner> cur?:Cursor@a|b ok = cur err =\n'
                 '  locals i:word\n  set i 0\n  pack cur i\n  return ok\nend\n',
                 'requires one exact shared view')
        sp.run([BINS/'vive','check',HERE/'slices.vive'], check=True)
        host_boundary(tmp)
        decl = sp.check_output(['lake','env','lean','--run','tools/declarations.lean','--',source],
                               cwd=CORE,text=True)
        procs = {proc['name']:proc for proc in json.loads(decl)['procedures']}
        for name, order in [('choose',['a','b']),('on_error',['b','a'])]:
            last = procs[name]['formals'][-1]
            assert last['loanFrom'] is None and last['loanFromAny']==order
        flags = ['-fsanitize=address,undefined','-fno-sanitize-recover=all'] if opts.sanitize else []
        ordered_count = ordered_union(tmp, flags)
        join_count = joined_inputs(tmp, flags)
        slice_count = slice_inputs(tmp, flags)
        exe = scalar_native(tmp, source, 'observe', 3, flags)
        cases = [(a,b,side) for a in (0,11,1<<63,2**64-1) for b in (0,a,22,2**64-1)
                for side in (0,1,2,2**64-1)]
        for (a,b,side),observed in zip(cases,outputs(exe,cases),strict=True):
            want=b if side else a
            assert observed==(1,want)
            r=sp.check_output([BINS/'nativeC','reference',source,'observe',str(a),str(b),str(side)])
            assert json.loads(r)==dict(status='ok',result=want)
    print(f'{len(cases)} native/reference nested projections, six wrong-lifetime refusals, '
          f'{slice_count} slice histories, declaration and host boundary; {ordered_count} ordered-set/Rust minima, '
          f'{join_count} three-input reference joins and three rejected joins')


if __name__=='__main__':
    main()
