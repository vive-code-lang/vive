"""Compare Surface execution with exported procedures and their native entries."""
import json
import os
import subprocess

from caller import BIN, CORE, SOURCE, run, run_cases


def emitted_result(work):
    source = work / 'anonymous.vive'
    source.write_text(r"""codes Bias columns amount:f32 label:bytes
  Half 1/2 "half"
  NegativeZero -0.0 b"\x00"
table Prices
  columns value:f32 id:u8
  1/2 0
  -0.0 1
static table Steps
  0
  1
fn next(result:word, seed:word=0):word
  result_ := seed
  static for step in Steps
    amount := Bias::amount[step]
    guard amount.bits == Prices::value[step].bits && Prices::id[step] == step
    result_ ^= amount.bits
  return result +% result_
fn borrow<T>(src:&T):&T => &src
pub fn adjusted(val x:word) -> err:word
  r := borrow(&x)?
  dup value r
  return next(value)?
record Point else:word derive copy forget
signature Pos v:Point vx:word
pub fn grouped(input0_:word):word
  worker := fn(..n:Pos, ..m:Pos):word
    return n.v.else *% m.vx +% m.v.else -% n.vx +% input0_
  return worker(Point(8),2,Point(16),7)?
""")
    row = subprocess.check_output([BIN/'surfaceCompiler', 'signature', source, '--entry', 'borrow<word>'])
    assert json.loads(row)['signatures'][0]['success'][0]['type'] == '&word@src'
    physical = work / 'physical.vive'
    subprocess.run([BIN/'surfaceCompiler', 'emit-core-export', source, '--entry', 'adjusted',
                    '--output', physical], check=True)
    bits = 0x3f000000 ^ 0x80000000
    run_cases(physical, adjusted=[(0, bits), (2**64 - 1, bits - 1)])
    subprocess.run([BIN/'surfaceCompiler', 'emit-core-export', source, '--entry', 'grouped',
                    '--output', physical], check=True)
    run_cases(physical, grouped=[(13, 83)])


def emitted_method(work):
    source = CORE/'std/tests/sync/flight.vive'
    physical = work/'flight.vive'
    subprocess.run([BIN/'surfaceCompiler', 'emit-core-export', source, '--entry', 'run',
                    '--output', physical], check=True)
    expected = subprocess.check_output([BIN/'vive', 'run', source, 'run', '2'])
    assert subprocess.check_output([BIN/'vive', 'run', physical, 'run', '2']) == expected


def emitted_edit(work):
    physical = work/'edited.vive'
    for source, entry in [(SOURCE.with_name('logical_calls.vive'), 'bump'), (CORE/'std/bit_reader_le.vive', 'bits_ones_le')]:
        subprocess.run([BIN/'surfaceCompiler', 'emit-core-export', source, '--entry', entry,
                        '--output', physical], check=True)
        # Imported opaque handles carry their declaring module's name.
        # Compare the two providers from the same caller's scope.
        caller = work / 'reader.vive'
        code = []
        for provider in (source, physical):
            caller.write_text(f'pub import "{os.path.relpath(provider, work)}" ({entry})\n')
            code.append(subprocess.check_output([BIN/'nativeC', 'export', caller, entry, 'vive_edit']))
        assert code[0] == code[1]

    source = work/'role.vive'
    source.write_text("""pub proc bump(edit `true`:u8, `else`) ok(=,`else`) err(=)
  `true` +%= 1
  `else` = word(`true`)
""")
    subprocess.run([BIN/'surfaceCompiler', 'emit-core-export', source, '--entry', 'bump', '-o', physical],
                   check=True)
    client = work/'client.vive'
    client.write_text("""import "edited.vive" (bump)
pub fn test(seed:word):word
  value := u8(seed)?
  invoke bump(true: edit value, else: total)?
  return total +% word(value)
""")
    run_cases(client, test=[(1, 4), (255, 0)])


def mixed_calls(work):
    path = work/'mixed.vive'
    path.write_text("""domain Word = word
fn step(x:Word):Word => Word(word(x) +% 1)
proc twice(val x:word, out?:word) -> out
  let y:Word
  invoke step(Word(x), y)?
  return word(y) *% 2
pub fn main(x:Word):Word => Word(twice(word(x))?)
""")
    cli = CORE.parent/'surface/vive'
    checked = json.loads(subprocess.check_output([cli,'check',path]))
    assert checked['core_admission'] == 'checked'
    observed = json.loads(subprocess.check_output([cli,'run',path,'--inputs','[19]']))
    assert observed['result'] == 40
    path.write_text(path.read_text().replace('invoke step(Word(x), y)?', 'drop(y)'))
    refused = subprocess.run([cli,'check',path], capture_output=True)
    assert refused.returncode and b"y" in refused.stderr


def packed_words(work):
    path = work / 'lanes.vive'
    source = SOURCE.with_name('packed_words.vive').read_text()
    path.write_text(source)
    cli = CORE.parent/'surface/vive'
    obs = json.loads(subprocess.check_output([cli,'run',path,'--inputs','[255,256]']))
    assert obs == {'status': 'ok', 'result': 256}
    path.write_text(source.replace('a, b, 8', 'a, b, b'))
    refused = subprocess.run([cli,'check',path], capture_output=True)
    assert refused.returncode and b"width" in refused.stderr


def emitted_unwind(work):
    fixtures = SOURCE.with_suffix('')
    source, projected = fixtures / 'unwind.vive', work / 'projected.vive'
    before, after = source.read_text().split('one, two, send := setup()?')
    projected.write_text('record Holder data:owner tag:word\n' + before +
                         'one, data, send := setup()?\n  two := Holder(move data, 0)\n  two.tag = mode' + after)
    paths = []
    for path in (source, projected):
        flat = work / (path.stem + '-flat.vive')
        subprocess.run([BIN / 'surfaceCompiler', 'emit-core-export', path, '--entry', 'run', '-o', flat], check=True)
        paths.extend((path, flat))
    reference = subprocess.check_output(['lake', 'env', 'lean', '--run', fixtures / 'Unwind.lean',
                                         *paths], cwd=CORE, text=True)
    native = ''
    for path in paths:
        with (work / 'generated.c').open('w') as out:
            subprocess.run([BIN / 'nativeC', 'export', path, 'run', 'vive_run'], check=True, stdout=out)
        subprocess.run([os.environ.get('CC', 'cc'), '-std=c11', '-O2', '-I', CORE / 'runtime',
                        '-I', work, fixtures / 'unwind.c', '-o', work / 'host'], check=True)
        native += subprocess.check_output([work / 'host'], text=True)
    assert native == reference, (native, reference)


if __name__ == '__main__':
    run(emitted_result, emitted_method, emitted_edit, mixed_calls, packed_words, emitted_unwind)
