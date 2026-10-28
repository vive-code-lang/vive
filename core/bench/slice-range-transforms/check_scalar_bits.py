"""Compare every observed floating bit and copy edge with Rust 1.88, including refusal."""
import itertools
import json
import os
from pathlib import Path
import subprocess as sp
import sys

issuer, out = map(Path, sys.argv[1:])
here = Path(__file__).resolve().parent
bins = issuer / '.lake/build/bin'
out.mkdir()
def invoke(argv, data=None):
    result = sp.run(argv, text=True, input=data, capture_output=True)
    if result.returncode:
        raise RuntimeError((list(map(str, argv)), result.returncode, result.stdout[-700:], result.stderr[-2000:]))
    return result.stdout
def tape(rows):
    return ''.join(' '.join(map(str, row))+'\n' for row in rows)

rustc = os.environ.get('RUSTC', 'rustc')
version = invoke([rustc, '--version']).strip()
assert version.startswith('rustc 1.88.0 ')
invoke([rustc, '--edition=2021', '-O', here/'scalar_bits.rs', '-o', out/'stock'])
patterns = {
    32: [(0,0x80000000,1,0x807fffff), (0x7f800001,0xff812345,0x7fc45678,0xffdabcde),
         (0x3f800000,0xbf800000,0x7f800000,0xff800000)],
    64: [(0,0x8000000000000000,1,0x800fffffffffffff),
         (0x7ff0000000000001,0xfff0123456789abc,0x7ff8456789abcdef,0xfffdabcdef012345),
         (0x3ff0000000000000,0xbff0000000000000,0x7ff0000000000000,0xfff0000000000000)],
}
qual = {}
maximum = 2**64-1
for width, patterns_for_width in patterns.items():
    d = out / str(width)
    d.mkdir()
    source = d/'bits.vive'
    lib = os.path.relpath(here.parents[1]/'std/slice_range_transfer.vive', d)
    template = (here/'scalar_bits.vive.in').read_text()
    source.write_text(template.replace('@LIB@', lib).replace('@T@', f'f{width}')
                          .replace('@DENY@', ' else failed' if width == 32 else ''))
    (d/'checked.stdout').write_text(invoke([bins/'vive', 'check', source]))
    unit = invoke([bins/'nativeC', 'export', source, 'bits', 'vive_bits'])
    (d/'unit.c').write_text(unit)
    calls = [s.strip() for s in unit.splitlines() if 'vv_buffer_copy_within(' in s]
    assert len(calls)==1 and 'sizeof(' in calls[0], calls
    invoke([os.environ.get('CC','clang-18'),'-std=c11','-O2','-fsanitize=address,undefined',
            '-fno-sanitize-recover=all','-I',issuer/'runtime','-I',d,here/'scalar_bits.c','-o',d/'bits'])
    rows = []
    for n in (0,1,4,6):
        offsets = sorted({0,1,n//2,n,n+1,maximum})
        for first,stop,dest in itertools.product(offsets, repeat=3):
            for pattern in patterns_for_width:
                rows.extend((n,first,stop,dest,i,*pattern) for i in range(n+1))
    rust = invoke([out/'stock'], tape((width,*row) for row in rows)).splitlines()
    observed = invoke([d/'bits'], tape(rows)).splitlines()
    assert len(rows)==len(observed)==len(rust)
    refs = []
    accepted = refused = 0
    with (d/'observed.tsv').open('w') as log:
        for i,(row,expected,value) in enumerate(zip(rows,rust,observed,strict=True)):
            n,first,stop,dest,index,*data = row
            valid = first<=stop<=n and dest<=n and stop-first<=n-dest
            original = (data*((n+3)//4))[:n]
            calc = original[:]
            if valid:
                calc[dest:dest+stop-first] = original[first:stop]
            result = int(valid) if index==n else calc[index]
            assert int(value)==int(expected)==result,(row,value,expected,result)
            print(*row,result,sep='\t',file=log)
            accepted += index==n and valid
            refused += index==n and not valid
            if i%293==0:
                reference = json.loads(invoke([bins/'nativeC','reference',source,'bits',*map(str,row),'--fuel','200000']))
                assert reference==dict(status='ok', result=result),(row,reference,result)
                refs.append([row,reference])
    (d/'reference.json').write_text(json.dumps(refs)+'\n')
    qual[str(width)] = dict(inspections=len(rows),accepted=accepted,refused=refused,reference=len(refs),call=calls[0])

# Measure the explicit instruction against a straight-line body with the same cleanup and exit.
fuel_source = out/'fuel.vive'
def body(name,copy):
    return f"""proc {name} in first:word stop:word dst:word result?:word ok = result err =
  locals vec:buffer<word>
  buffer.init vec 0 else init_failed
{copy}  set result 1
  jump done
{"denied:"+chr(10)+"  set result 0"+chr(10)+"  jump done"+chr(10) if copy else ""}done:
  drop vec
  return ok
init_failed:
  return err
end
"""
fuel_source.write_text('import storage\n'+body('baseline','')+body('checked','  buffer.copy_within vec first stop dst else denied\n'))
def minfuel(root,offset,expected):
    history = []
    for fuel in range(1,24):
        p = sp.run([bins/'nativeC','reference',fuel_source,root,'0','0',str(offset),'--fuel',str(fuel)],
                   text=True,capture_output=True)
        history.append([fuel,p.returncode,p.stdout,p.stderr])
        if p.returncode==0:
            assert json.loads(p.stdout)==dict(status='ok',result=expected)
            return fuel,history
        assert 'exhausted its instruction fuel' in p.stderr,p.stderr
    raise AssertionError(root)
fuels = [minfuel('baseline',0,1),minfuel('checked',0,1),minfuel('checked',1,0)]
assert fuels[1][0]==fuels[0][0]+1==fuels[2][0],fuels
(out/'fuel.json').write_text(json.dumps(fuels)+'\n')
qual.update(rust=version,fuel=[f[0] for f in fuels],
            fixture=invoke(['git','-C',here,'rev-parse','HEAD']).strip(),
            issuer=invoke(['git','-C',issuer,'rev-parse','HEAD']).strip())
(out/'qualification.json').write_text(json.dumps(qual,indent=2)+'\n')
print(qual)
