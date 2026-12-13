"""Exercise word windows, UTF-8 validation and one-head histories."""
import csv
import ctypes
import shutil

from check import ROOT, invoke, run
from mixed_oracle import WORD, module, observe


def word_window(tmp):
    pkg=tmp/'window'
    pkg.mkdir()
    (pkg/'api.vive').write_text('module window; domain I=0..4294967295; sum Seen { Value(I), Empty } '
        'inspect(view data:Words)->Seen exits ok(x)=Value(x),err()=Empty; '
        'pub run(view data:Words,first:I,last:I)->Bool;')
    (pkg/'core.vive').write_text('implements inspect in data x?\n  locals n:word\n  span.len n data\n'
        '  eq n 0 -> empty ready\nready:\n  set x 1\n  return ok\nempty:\n  return err\nend')
    (pkg/'source.vive').write_text('module window; implements run(data,first,last) { '
        'match inspect(data[first..last]) { Value(x)=>{return true;} Empty=>{return false;} } }')
    (pkg/'vive.toml').write_text('[package]\nlanguage="1"\nname="windows"\nversion="1"\n'
        +module('window',interface='api.vive',core=['core.vive'],surface=['source.vive'])
        +'[exports]\n"window.run"="vive_window"\n')
    cache=tmp/'window-cache'
    out=pkg/'window.so'
    invoke(pkg, cache, 'build', '-o', out)
    run=ctypes.CDLL(str(out)).vive_window
    run.argtypes=[ctypes.POINTER(WORD),ctypes.c_size_t,WORD,WORD,ctypes.POINTER(WORD)]
    run.restype=ctypes.c_bool
    data=(WORD*3)(10,20,30)
    for first,last,expected in [(1,3,1),(2,2,0),(2,1,None),(0,4,None)]:
        ref = invoke(pkg, cache, 'run', '--entry', 'window.run', '--inputs', 'span:10,20,30', str(first), str(last))
        assert ref==dict(status='err' if expected is None else 'ok',result=expected)
        result=WORD(99)
        assert run(data,len(data),first,last,ctypes.byref(result))==(expected is not None)
        assert result.value==(99 if expected is None else expected)
    print('Word subviews preserve both callee exits and the earlier window-bounds failure.')


def utf8(tmp):
    pkg=tmp/'utf8'
    pkg.mkdir()
    (pkg/'api.vive').write_text('module text; domain Word=0..18446744073709551615; '
        'sum Scan { Ok(Word), Err(Word,Word) } '
        'scan(view src:Bytes)->Scan exits ok(valid)=Ok(valid),err(valid,error)=Err(valid,error); '
        'pub valid(view input:Bytes)->Bool;')
    (pkg/'scan.vive').write_text('implements scan in src valid? error?\n'
        '  call utf8_validate src valid error -> yes no\nyes:\n  return ok\nno:\n  return err\nend')
    (pkg/'policy.vive').write_text('module text; implements valid(input) { '
        'match scan(input) { Ok(_) => { return true; } Err(_,_) => { return false; } } }')
    (pkg/'policy-core.vive').write_text('implements valid in input answer?\n  locals size?:word error?:word\n'
        '  call scan input size error -> yes no\nyes:\n  set answer 1\n  return ok\nno:\n  set answer 0\n  return ok\nend')
    (pkg/'client.vive').write_text('proc accept in input:bytes answer?:word ok = answer err =\n'
        '  call text.valid input answer ?\n  return ok\nend')
    cases=[(b'',1),('Aé'.encode(),1),(b'\xc3(',0),(b'a'*31+b'\xf0\x9f\xa6\x86',1),
           (b'a'*31+b'\xf0\x9f\xa6',0)]
    cache=tmp/'utf8-cache'
    for arm in ('surface','core'):
        cores=['scan.vive','client.vive']
        if arm=='core':
            cores.append('policy-core.vive')
        (pkg/'vive.toml').write_text('[package]\nlanguage="1"\nname="utf8"\nversion="1"\n[dependencies]\nstd={modules=["utf8"]}\n'
            +module('text',interface='api.vive',core=cores,surface=['policy.vive'] if arm=='surface' else [])
            +'[exports]\n"text.accept"="vive_accept_utf8"\n')
        out=pkg/(arm+'.so')
        invoke(pkg, cache, 'build', '-o', out)
        accept=ctypes.CDLL(str(out)).vive_accept_utf8
        accept.argtypes=[ctypes.c_void_p,ctypes.c_size_t,ctypes.POINTER(WORD)]
        accept.restype=ctypes.c_bool
        for data,expected in cases:
            result=WORD(99)
            assert accept(data,len(data),ctypes.byref(result)) and result.value==expected
            obs = invoke(pkg, cache, 'run', '--entry', 'text.accept', '--inputs', 'hex:'+data.hex())
            assert obs==dict(status='ok',result=expected),obs
    print('UTF-8 stdlib validator: both policy languages return the expected answer on five inputs.')


def history(tmp):
    fixture=ROOT/'surface/tests/algorithms/one-head-history'
    p=tmp/'history';p.mkdir()
    shutil.copy(fixture/'source.vive',p/'source.vive')
    name='defra.one_head_history'
    (p/'vive.toml').write_text('[package]\nlanguage="1"\nname="history"\nversion="1"\n[dependencies]\nstd={modules=["owned_vector"]}\n'+
        module(name,surface=['source.vive'])+f'[exports]\n"{name}.run"="vive_walk"\n')
    out=p/'walk.so';cache=tmp/'walk-cache'
    invoke(p, cache, 'build', '-o', out)
    fn=ctypes.CDLL(str(out)).vive_walk
    with (fixture/'histories.tsv').open() as source:
        for r in csv.DictReader(source,delimiter='\t'):
            inputs=[int(r[k]) for k in ('parents','availability','root','depth','fuel')]
            words=[int(r['tag']),int(r['value'])]
            observe(p,cache,fn,name+'.run',inputs,words,words)
    print('One-head history: 14 original histories through the package Reference and native worker.')


if __name__ == "__main__":
    run(word_window, utf8, history)
