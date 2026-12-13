"""Compare Surface execution with exported procedures and their native entries."""
import json
import subprocess

from caller import BIN, CORE, SOURCE, run, run_cases


def emitted_result(work):
    source = work / 'anonymous.vive'
    source.write_text(r"""codes Bias columns amount:f32 label:bytes
  Half 1/2 "half"
  NegativeZero -0.0 b"\x00"
static table Steps
  0
  1
private fn next(result:word seed:word=0) -> word
  result_ := seed
  static for step in Steps
    amount := Bias_amount[step]
    result_ ^= amount.bits
  result +% result_
private fn borrow<T>(src:&T) -> &T = &src
fn adjusted(val x:word) -> err:word
  r := borrow(&x)?
  dup value r
  return next(value)?
""")
    physical = work / 'physical.vive'
    subprocess.run([BIN/'surfaceCompiler', 'emit-core-export', source, '--entry', 'adjusted',
                    '--output', physical], check=True)
    bits = 0x3f000000 ^ 0x80000000
    run_cases(physical, adjusted=[(0, bits), (2**64 - 1, bits - 1)])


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
        direct, exported = (subprocess.run([BIN/'nativeC', 'export', p, entry, 'vive_edit'],
                                          capture_output=True) for p in (source, physical))
        if entry == 'bump':
            assert direct.returncode == exported.returncode == 0 and direct.stdout == exported.stdout
        else:
            for result in (direct, exported):
                assert result.returncode and b"passes edit input 'pos' by value" in result.stderr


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


def packed_words(work):
    path = work / 'lanes.vive'
    source = SOURCE.with_name('packed_words.vive').read_text()
    path.write_text(source)
    cli = CORE.parent/'surface/vive'
    obs = json.loads(subprocess.check_output([cli,'run',path,'--inputs','[255,256]']))
    assert obs == {'status':'ok','value':256}
    path.write_text(source.replace('a,b,8', 'a,b,b'))
    refused = subprocess.run([cli,'check',path], capture_output=True)
    assert refused.returncode and b"width" in refused.stderr


if __name__ == '__main__':
    run(emitted_result, emitted_method, emitted_edit, mixed_calls, packed_words)
