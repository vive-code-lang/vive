"""Exercise mixed calls, signed views and checked offsets in standalone files."""
import ctypes
import json
import subprocess

from check import ROOT, run


def framed_calls(tmp):
    """Cross a real file import on both exits, including caller-visible retained words."""
    source = tmp/'ops.vive'
    source.write_text('module math; domain Digit=0..9; '
                      'pub identity(x:Digit)->Digit { return x; } '
                      'pub checked(x:Digit)->Digit { return identity(x); }')
    (tmp/'words.vive').write_text('''import ops.vive
proc mix in x:word mask:word ok = err =
surface -> x {
  if mask == 0 { return; }
  return (x +% 1) & mask;
}
end
proc from_core in n:word mask:word result?:word ok = result err =
  locals digit:word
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
    # The physical body in this scalar module is parsed before m is bound.
    # The expression supplies a detached word to the mutating physical worker.
    domain = 'pub domain Word = 0 .. 18446744073709551615; '
    source.write_text('module ops; ' + domain +
                      'pub proc adjust(x:word, out?:word) ok(=,out) err(=) { x = x +% 1; return ok(out = x); }')
    entry = tmp/'entry.vive'
    entry.write_text('module entry; import ops as m; ' + domain +
                     'pub proc score(val x:word, out?:word) ok(=,out) err(=) { return ok(out = m.adjust(x) +% x); }')
    result = subprocess.check_output([bin, 'run', entry, 'score', '7'], text=True)
    assert json.loads(result) == {'status':'ok','result':15}
    source.write_text('module math; domain Digit=0..9; pub f(x:Digit)->Digit { return x +% 1; }')
    bad=subprocess.run([bin,'check',source],text=True,capture_output=True)
    assert bad.returncode and 'built-in integer or a full unsigned domain' in bad.stderr, bad
    module=tmp/'names.vive'
    module.write_text('proc names in v3:word _v3:word out?:word ok = out err =\n'
                      'surface {\n  total := v3 +% _v3; return total & v3;\n}\nend\n')
    result=subprocess.check_output([bin,'run',module,'names','7','3'],text=True)
    assert json.loads(result)=={'status':'ok','result':2}
    module.write_text('proc observe in x:word result?:word ok = result err =\n'
                      'surface {\n  return twice(x, 7) +% x;\n}\nend\n'
                      'private proc twice in x:word minimum:word result?:word ok = result err =\n'
                      '  le minimum x ?\n  add x x x\n  set result x\n  return ok\nend\n')
    for x,expected in [(3,{'status':'err','result':None}),(9,{'status':'ok','result':27})]:
        result=subprocess.check_output([bin,'run',module,'observe',str(x)],text=True)
        assert json.loads(result)==expected


def framed_call_graph(tmp):
    """Recursion can cross separately lowered body groups."""
    path = tmp/'chain.vive'
    def definition(i, target):
        return (f'proc f{i} in val x:word out?:word ok = out err =\n'
                f'surface {{\n  return {target};\n}}\nend\n')
    bodies = [definition(i, f'f{i+1}(x)') for i in range(6)]
    path.write_text(''.join(bodies) + definition(6, 'x'))
    compiler = ROOT/'core/.lake/build/bin/vive'
    result = subprocess.check_output([compiler,'run',path,'f0','42'], text=True)
    assert json.loads(result) == {'status':'ok','result':42}
    terminal = definition(6, 'f0(x - 1) + 2').replace('  return', '  if x == 0 { return 0; } return')
    path.write_text(''.join(bodies) + terminal)
    result = subprocess.check_output([compiler,'run',path,'f0','3'], text=True)
    assert json.loads(result) == {'status':'ok','result':6}


def signed_view(tmp):
    source = tmp / 'signed.vive'
    source.write_text('module signed; domain Offset = -128..127; '
                      'pub shift(view bytes:Bytes, n:Offset)->Offset { return Offset(bytes[0]) + n; }')
    unit, code, library = (tmp / name for name in ('shift.vive', 'shift.c', 'shift.so'))
    subprocess.run([ROOT / 'surface/vive', 'emit-core-export', source, '--entry', 'shift',
                    '--calls', 'auto', '--output', unit], check=True)
    code.write_bytes(subprocess.check_output([ROOT/'core/.lake/build/bin/nativeC', 'export', unit, 'surface_export', 'vive_shift']))
    subprocess.run(['clang', '-O2', '-shared', '-fPIC', '-I', ROOT/'core/runtime', code, '-o', library], check=True)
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
    source.write_text('''proc inspect in src:mutbytes start:word stop:word out?:word ok = out err =
surface {
  return tail(src[start..stop]);
}
end
private proc tail in part:bytes result?:word ok = result err =
surface {
  return Word(part[Word(part.len) - 1]);
}
end
proc scan in n:word out?:word ok = out err =
surface {
  total := Word(0);
  for i in 0..n {
    if i == 3 { break; }
    total = total + i;
  }
  if n < 2 { n = n + 3; }
  return total + n;
}
end
''')
    executable = ROOT/'core/.lake/build/bin/vive'
    for n, result in [(0,3), (1,4), (2,3), ((1<<64)-1,None)]:
        got = json.loads(subprocess.check_output([executable,'run',source,'scan',str(n)]))
        assert got == {'status':'err' if result is None else 'ok','result':result}, (n,got)
    generated = subprocess.check_output([ROOT/'core/.lake/build/bin/nativeC','export',source,'inspect','vive_window'])
    c = tmp/'window.c'
    c.write_bytes(generated)
    lib = tmp/'window.so'
    subprocess.run(['clang','-std=c11','-shared','-fPIC','-I',ROOT/'core/runtime',c,'-o',lib],check=True)
    fn = ctypes.CDLL(str(lib)).vive_window
    word = ctypes.c_uint64
    fn.argtypes = [ctypes.c_void_p,ctypes.c_size_t,word,word,ctypes.POINTER(word)]
    fn.restype = ctypes.c_bool
    for first, stop, expected in [(1,3,ord('c')), (0,4,ord('d')), (2,2,None), (3,2,None), (0,5,None)]:
        value = word(909)
        ok = fn(b'abcd',4,first,stop,ctypes.byref(value))
        assert (ok,value.value) == (expected is not None,909 if expected is None else expected)
    source.write_text('proc shift in n:word out?:word ok = out err =\nsurface {\n'
                      '  count := 1; return n >> count;\n}\nend\n')
    bad = subprocess.run([executable,'check',source],text=True,capture_output=True)
    assert bad.returncode == 1 and ':3:' in bad.stderr and 'S_INFERENCE' in bad.stderr, bad


def checked_offsets(tmp):
    """A quotient can guard a product. Replacing the count invalidates that proof."""
    file = tmp/'offset.vive'
    file.write_text('''proc position in start:word step:word count:word limit:word replace:word out?:word ok = out err =
surface {
  room := limit - start;
  if count > room / step { return; }
  if replace != 0 { count = start; }
  return start + count * step;
}
end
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
