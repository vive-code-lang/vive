"""Exercise generics, loans and split output sets across the source boundary."""
import ctypes
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

CORE = Path(__file__).resolve().parents[3]
BIN = CORE / '.lake/build/bin'
SOURCE = Path(__file__).with_suffix('.vive')
CASES = [(0, 7), (32, 2), (225, 13), (15, 2**64 - 15)]


def run_cases(path, name, work, cases=CASES):
    unit = work / (name + '.c')
    with unit.open('w') as dest:
        subprocess.run([BIN/'nativeC', 'export', path, name, 'vive_frame_result'], stdout=dest, check=True)
    library = work / (name + '.so')
    subprocess.run([os.getenv('CC', 'cc'), '-std=c11', '-shared', '-fPIC', '-I', CORE/'runtime',
                    unit, '-o', library], check=True)
    exported = ctypes.CDLL(str(library)).vive_frame_result
    exported.argtypes = [ctypes.c_uint64, ctypes.POINTER(ctypes.c_uint64)]
    exported.restype = ctypes.c_bool
    for x, expected in cases:
        reference = subprocess.check_output([BIN/'vive', 'run', path, name, str(x)])
        assert json.loads(reference) == {'status': 'ok', 'result': expected}, reference
        value = ctypes.c_uint64(123)
        assert exported(x, ctypes.byref(value)) and value.value == expected, (name, x, value.value)


def mixed_calls(work):
    path = work/'mixed.vive'
    path.write_text("""module mixed;
domain Word = 0..18446744073709551615;
step(x:Word)->Word { return x +% 1; }
proc twice(val x:word, out?:word) ok(=,out) err(=) {
  let y:word;
  invoke step(x,y) ?;
  return ok(out = y *% 2);
}
pub main(x:Word)->Word { return twice(x); }
""")
    cli = CORE.parent/'surface/vive'
    checked = json.loads(subprocess.check_output([cli,'check',path]))
    assert checked['core_admission'] == 'checked'
    observed = json.loads(subprocess.check_output([cli,'run',path,'--inputs','[19]']))
    assert observed['value'] == 40
    path.write_text(path.read_text().replace('invoke step(x,y) ?;', 'drop(y);'))
    refused = subprocess.run([cli,'check',path], capture_output=True)
    assert refused.returncode and b"y" in refused.stderr


def package_calls(work):
    project = work/'packet'
    shutil.copytree(CORE/'tests/integration/packages/mixed',project)
    (project/'policy.vive').write_text("""frame module packet;
proc valid(input:bytes, val index:word, answer?:word) ok(input,index,answer) err(input,index) {
  let value:word;
  invoke read(input,index,value) -> found, short;
found:
  return ok(answer = value != 0);
short:
  return ok(answer = 0);
}
""")
    for data, expected in [('01000000',1),('01',0)]:
        response = subprocess.check_output([CORE.parent/'vive','package','run',project,
                                            '--entry','packet.accept','--inputs','hex:'+data,'0',
                                            '--cache',work/'cache'])
        assert json.loads(response) == {'result':expected,'status':'ok'}


def main():
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        frame = work / SOURCE.name
        frame.write_text(SOURCE.read_text())
        caller = work / 'client.vive'
        caller.write_text('import frame_places.vive\n'
                          'proc client in val x:word out?:word ok = out err =\n'
                          '  call tagged x out ?\n  return ok\nend\n')
        run_cases(frame, 'tagged', work)
        run_cases(frame, 'observed', work, [(0, 0), (4, 6), (2**64 - 1, 2**64 - 1)])
        run_cases(caller, 'client', work)
        mixed_calls(work)
        package_calls(work)
        # Consuming an affine input on both paths invalidates a later release.
        frame.write_text(SOURCE.read_text().replace('ref.local(key, item);',
                                                     'drop(box);\n  ref.local(key, item);'))
        rejected = subprocess.run([BIN/'vive', 'check', frame], capture_output=True, text=True)
        assert rejected.returncode == 1 and 'box' in rejected.stderr, rejected
    print('Physical Surface procedures preserve split outputs, generic owner transfer and checked loans.')


if __name__ == '__main__':
    main()
