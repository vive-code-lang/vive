"""Exercise mixed calls, signed views and checked offsets in standalone files."""
import ctypes
import json
import subprocess

from check import ROOT, run


def framed_calls(tmp):
    """Cross a real file import on both exits, including caller-visible retained words."""
    source = tmp/'ops.vive'
    source.write_text('pub fn checked(x:word):word\n  guard x <= 9\n  return x\n')
    (tmp/'words.vive').write_text('''import ops (checked)
fn mix(edit x:word, mask:word)
  if mask == 0
    fail
  x = (x +% 1) & mask
pub proc from_core in n:word mask:word result?:word ok = result err =
  call mix n mask -> used refused
used:
  call checked n result ?
  return ok
refused:
  set result n
  return ok
end
''')
    bin = ROOT/'core/.lake/build/bin/vive'
    def run(x, mask):
        result = subprocess.check_output([bin,'run',tmp/'words.vive','from_core',str(x),str(mask)],text=True)
        return json.loads(result)
    assert run((1<<64)-1, 7) == {'status':'ok','result':0}
    assert run(22, 0) == {'status':'ok','result':22}
    assert run(18, 255) == {'status':'err','result':None}
    # A physical callee may edit its word. Pass a copy and read the original after the call.
    source.write_text('pub proc adjust in x:word out?:word ok = out err =\n'
                      '  add x x 1\n  set out x\n  return ok\nend\n')
    entry = tmp/'entry.vive'
    entry.write_text('import ops (adjust)\npub fn score(x:word):word\n'
                     '  y := x\n  invoke adjust(y, z)?\n  return z +% x\n')
    result = subprocess.check_output([bin, 'run', entry, 'score', '7'], text=True)
    assert json.loads(result) == {'status':'ok','result':15}
    module=tmp/'names.vive'
    module.write_text('pub fn names(v3 _v3:word):word\n'
                      '  total := v3 +% _v3\n  return total & v3\n')
    result=subprocess.check_output([bin,'run',module,'names','7','3'],text=True)
    assert json.loads(result)=={'status':'ok','result':2}
    module.write_text('pub fn observe(x:word):word\n'
                      '  y := x\n  limit := 7\n  invoke twice(y, limit, out)?\n  return out +% x\n'
                      'proc twice in x:word minimum:word result?:word ok = result err =\n'
                      '  le minimum x ?\n  add x x x\n  set result x\n  return ok\nend\n')
    for x,expected in [(3,{'status':'err','result':None}),(9,{'status':'ok','result':27})]:
        result=subprocess.check_output([bin,'run',module,'observe',str(x)],text=True)
        assert json.loads(result)==expected


def framed_call_graph(tmp):
    """Recursion can cross separately lowered body groups."""
    path = tmp/'chain.vive'
    def definition(i, target):
        return f'pub fn f{i}(x:word):word\n  return {target}\n'
    bodies = [definition(i, f'f{i+1}(x)?') for i in range(6)]
    path.write_text(''.join(bodies) + definition(6, 'x'))
    compiler = ROOT/'core/.lake/build/bin/vive'
    result = subprocess.check_output([compiler,'run',path,'f0','42'], text=True)
    assert json.loads(result) == {'status':'ok','result':42}
    terminal = 'fn f6(x:word):word\n  if x == 0\n    return 0\n  return f0(x - 1)? + 2\n'
    path.write_text(''.join(bodies) + terminal)
    result = subprocess.check_output([compiler,'run',path,'f0','3'], text=True)
    assert json.loads(result) == {'status':'ok','result':6}


def export(tmp, source, name):
    code, library = tmp / (name + '.c'), tmp / (name + '.so')
    code.write_bytes(subprocess.check_output([ROOT/'core/.lake/build/bin/nativeC',
                                              'export', source, name, 'vive_' + name]))
    subprocess.run(['clang', '-std=c11', '-shared', '-fPIC', '-I', ROOT/'core/runtime',
                    code, '-o', library], check=True)
    return library


def signed_view(tmp):
    source = tmp / 'signed.vive'
    source.write_text('pub fn shift(src:bytes, n:i64):i64\n'
                      '  return i64(i8(src[0]) + i8(n))\n')
    library = export(tmp, source, 'shift')
    shift = ctypes.CDLL(str(library)).vive_shift
    word = ctypes.c_int64
    shift.argtypes = [ctypes.c_void_p, ctypes.c_size_t, word, ctypes.POINTER(word)]
    shift.restype = ctypes.c_bool
    for data, n, answer in [(b'a', -100, -3), (b'a', 32, None), (b'', 0, None)]:
        result = word(910)
        ok = shift(data, len(data), n, ctypes.byref(result))
        assert (ok, result.value) == (answer is not None, 910 if answer is None else answer)


def framed_windows(tmp):
    """A window has its own extent. Its lifetime ends on either call exit."""
    source = tmp/'windows.vive'
    source.write_text('''pub fn inspect(edit src:mutbytes, start stop:word):word
  return tail(src[start..stop])?
fn tail(part:bytes):word
  return word(part[part.len - 1])
pub fn scan(val n:word):word
  total := 0
  for i in 0..n
    if i == 3
      break
    total += i
  if n < 2
    n += 3
  return total + n
''')
    executable = ROOT/'core/.lake/build/bin/vive'
    for n, result in [(0,3), (1,4), (2,3), ((1<<64)-1,None)]:
        got = json.loads(subprocess.check_output([executable,'run',source,'scan',str(n)]))
        assert got == {'status':'err' if result is None else 'ok','result':result}, (n,got)
    lib = export(tmp, source, 'inspect')
    fn = ctypes.CDLL(str(lib)).vive_inspect
    word = ctypes.c_uint64
    fn.argtypes = [ctypes.c_void_p,ctypes.c_size_t,word,word,ctypes.POINTER(word)]
    fn.restype = ctypes.c_bool
    for first, stop, expected in [(1,3,ord('c')), (0,4,ord('d')), (2,2,None), (3,2,None), (0,5,None)]:
        value = word(909)
        ok = fn(b'abcd',4,first,stop,ctypes.byref(value))
        assert (ok,value.value) == (expected is not None,909 if expected is None else expected)


def checked_offsets(tmp):
    """A quotient can guard a product. Replacing the count invalidates that proof."""
    file = tmp/'offset.vive'
    file.write_text('''pub fn position(start step:word, val count:word, limit replace:word):word
  room := limit - start
  if count > room / step
    fail
  if replace != 0
    count = start
  return start + count * step
''')
    word = (1 << 64) - 1
    for start, step, count, cap, replace, expected in [
        (2,3,4,14,0,14), (2,3,4,13,0,None), (4,0,0,8,0,None),
        (word-8,4,2,word,0,word), (word-4,3,1,word,1,None),
    ]:
        result = subprocess.check_output([ROOT/'core/.lake/build/bin/vive','run',file,'position',
                                          *map(str,(start,step,count,cap,replace))],text=True)
        assert json.loads(result) == {'status':'err' if expected is None else 'ok','result':expected}


if __name__ == "__main__":
    run(framed_calls, framed_call_graph, signed_view, framed_windows, checked_offsets)
