"""Exercise word windows, UTF-8 validation and one-head histories."""
import csv
import ctypes
import shutil

from check import ROOT, invoke, run
from mixed_oracle import WORD, module, observe


def word_window(tmp):
    pkg = tmp / 'window'
    pkg.mkdir()
    (pkg / 'api.vive').write_text("""domain Index = 0..=4294967295
fn inspect(data:span) -> value:Index
pub fn run(data:span
           first last:Index):bool
""")
    (pkg / 'core.vive').write_text("""implements inspect in data x?
  locals n:word
  span.len n data
  eq n 0 -> empty ready
ready:
  int.set x 1
  return ok
empty:
  return err
end
""")
    (pkg / 'source.vive').write_text("""implements run(data,
  first, last
)
  match try inspect(data[first..last])
    ok(x) => return x == 1
    err => return false
""")
    (pkg / 'vive.toml').write_text('[package]\nlanguage="1"\nname="windows"\nversion="1"\n'
        + module('window','core.vive','source.vive',interface='api.vive')
        + '[exports]\n"window.run"="vive_window"\n')
    cache, out = tmp/'window-cache', pkg/'window.so'
    invoke(pkg, cache, 'build', '-o', out)
    run = ctypes.CDLL(str(out)).vive_window
    run.argtypes = [ctypes.POINTER(WORD),ctypes.c_size_t,WORD,WORD,ctypes.POINTER(WORD)]
    run.restype = ctypes.c_bool
    data = (WORD*3)(10,20,30)
    for first, last, expected in [(1,3,True),(2,2,False),(2,1,None),(0,4,None)]:
        ref = invoke(pkg, cache, 'run', '--entry', 'window.run', '--inputs', 'span:10,20,30', str(first), str(last))
        assert ref == dict(status='err' if expected is None else 'ok', result=expected), ref
        result = WORD(99)
        assert run(data,len(data),first,last,ctypes.byref(result)) == (expected is not None)
        assert result.value == (99 if expected is None else expected)
    print('Word subviews preserve both callee exits and earlier bounds failures.')


def utf8(tmp):
    pkg = tmp / 'utf8'
    pkg.mkdir()
    (pkg / 'api.vive').write_text('fn scan(src:bytes) -> valid:word ! valid, error:word\n'
                                  'pub fn valid(input:bytes):bool\n')
    (pkg / 'scan.vive').write_text("""import std.utf8 (utf8_validate)
implements scan in src valid? error?
  call utf8_validate src valid error -> yes no
yes:
  return ok
no:
  return err
end
""")
    (pkg / 'policy.vive').write_text("""implements valid(input)
  match try scan(input)
    ok(_) => return true
    err(_,_) => return false
""")
    (pkg / 'policy-core.vive').write_text("""implements valid in input answer?
  locals size?:word error?:word
  call scan input size error -> yes no
yes:
  bool-set answer true
  return ok
no:
  bool-set answer false
  return ok
end
""")
    (pkg / 'client.vive').write_text('pub proc accept in input:bytes answer?:bool ok = answer err =\n'
                                     '  call valid input answer ?\n  return ok\nend\n')
    cases = [(b'',True),('Aé'.encode(),True),(b'\xc3(',False),(b'a'*31+b'\xf0\x9f\xa6\x86',True),
             (b'a'*31+b'\xf0\x9f\xa6',False)]
    cache = tmp / 'utf8-cache'
    for arm in ('policy','policy-core'):
        (pkg / 'vive.toml').write_text('[package]\nlanguage="1"\nname="utf8"\nversion="1"\n'
            '[dependencies]\nstd={modules=["utf8"]}\n'
            + module('text','scan.vive','client.vive',arm+'.vive',interface='api.vive')
            + '[exports]\n"text.accept"="vive_accept_utf8"\n')
        out = pkg / (arm+'.so')
        invoke(pkg, cache, 'build', '-o', out)
        accept = ctypes.CDLL(str(out)).vive_accept_utf8
        accept.argtypes = [ctypes.c_void_p,ctypes.c_size_t,ctypes.POINTER(WORD)]
        accept.restype = ctypes.c_bool
        for data,expected in cases:
            result = WORD(99)
            assert accept(data,len(data),ctypes.byref(result)) and result.value == expected
            obs = invoke(pkg, cache, 'run', '--entry', 'text.accept', '--inputs', 'hex:'+data.hex())
            assert obs == dict(status='ok',result=expected), obs
    print('UTF-8 validation agreed on both policy implementations and five inputs.')


def history(tmp):
    fixture = ROOT / 'surface/tests/algorithms/one-head-history'
    pkg = tmp / 'history'
    pkg.mkdir()
    shutil.copy(fixture / 'walk.vive', pkg / 'lib.vive')
    (pkg / 'vive.toml').write_text('''[package]
language="1"
name="history"
version="1"
[dependencies]
std={modules=["owned_vector","result"]}
[exports]
observe="vive_walk"
''')
    out, cache = pkg / 'walk.so', tmp / 'walk-cache'
    invoke(pkg, cache, 'build', '-o', out)
    fn = ctypes.CDLL(str(out)).vive_walk
    with (fixture/'histories.tsv').open() as source:
        for r in csv.DictReader(source, delimiter='\t'):
            inputs = [int(r[k]) for k in ('parents','availability','root','depth','fuel')]
            words = [int(r['tag']),int(r['value'])]
            observe(pkg, cache, fn, 'observe', inputs, words, words)
    print('One-head history: 14 original histories through the package Reference and native worker.')


if __name__ == "__main__":
    run(word_window, utf8, history)
