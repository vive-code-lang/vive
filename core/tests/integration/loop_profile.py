"""A frequently bypassed loop should select a different legal route on both backends."""
import ctypes
import json
import os
from pathlib import Path
import subprocess
import tempfile


CORE = Path(__file__).resolve().parents[2]
BIN = CORE/'.lake/build/bin'
SOURCE = CORE/'bench/optimizer/byte-loops/loops.vive'
WORD = ctypes.c_uint64


def emit(command, env):
    return subprocess.check_output(command, env=env, text=True)


def plans(source, root, env):
    report = json.loads(emit([BIN/'vive', 'loops', source, root, '--json'], env))
    return report['profiles'][0]['plan']['offers']


def main(directory):
    plain = {k:v for k,v in os.environ.items() if k!='VIVE_LOOP_PROFILE'}
    path = directory/'profile.tsv'
    measured = {**plain,'VIVE_LOOP_PROFILE':str(path)}
    picked = next(o for o in plans(SOURCE, 'sum_range', plain) if o['disposition'] == 'selected')
    path.write_text(f"history\tsum_range\tc\t{picked['entry']}\t{picked['kind']}\t{picked['index']}\t*\t64\t64\t0\t0\t0\t64\n")
    priced = next(o for o in plans(SOURCE, 'sum_range', measured) if o['cost']['observedWork'] is not None)
    assert priced['disposition'] == 'cost' and priced['cost']['score'] < 0

    saved = directory/'sum.vir'
    emit([BIN/'vive', 'opt', 'repro', SOURCE, 'sum_range', '--out', saved], measured)
    replay = json.loads(emit([BIN/'vive', 'opt', 'replay', saved, '--through', 'loops', '--json'], plain))
    offers = replay['profiles'][0]['plan']['offers']
    assert any(o['disposition'] == 'cost' and o['cost'] == priced['cost'] for o in offers)

    rust = emit([CORE / "tools/rust_host.py",'export',SOURCE,'sum_range'],measured)
    driver = '''
fn main() {
    let x: Vec<u8> = (0..16).collect();
    for start in 0..20 { for stop in 0..20 {
        let expected = if start >= stop { Some(0) } else {
            x.get(start..stop).map(|s|s.iter().map(|&v| u64::from(v)).sum())
        };
        assert_eq!(evaluate(&x,start as u64,stop as u64),expected);
    }}
}
'''
    (directory/'sum.rs').write_text(rust+driver)
    subprocess.run([CORE / "tools/rust_host.py", "rustc", '-Awarnings','-O',directory/'sum.rs','-o',directory/'rust'],check=True)
    subprocess.run([directory/'rust'],check=True)

    c = emit([BIN/'nativeC','export',SOURCE,'sum_range','vive_sum'],measured)
    (directory/'sum.c').write_text(c)
    lib = directory/'sum.so'
    subprocess.run([os.environ.get('CC','clang'),'-O3','-fPIC','-shared','-I',CORE/'runtime',directory/'sum.c','-o',lib],check=True)
    fn = ctypes.CDLL(str(lib)).vive_sum
    fn.argtypes = [ctypes.POINTER(ctypes.c_ubyte),ctypes.c_size_t,WORD,WORD,ctypes.POINTER(WORD)]
    fn.restype = ctypes.c_bool
    data = (ctypes.c_ubyte*16)(*range(16))
    for start in range(20):
        for stop in range(20):
            output = WORD(12345)
            ok = fn(data,16,start,stop,ctypes.byref(output))
            expected = sum(range(start,stop)) if start>=stop or stop<=16 else None
            assert (ok,output.value)==(expected is not None,expected if expected is not None else 12345)
    print('800 profiled C and Rust range outcomes matched')


def replay_widths(directory):
    source = CORE/'tests/integration/typed_lanes/maps.vive'
    root = 'conditional_map'
    profile = directory/'lanes.tsv'
    env = {**os.environ, 'VIVE_LOOP_PROFILE': str(profile)}
    widths = f"lanes\t{root}\tc\t2\t8\n"
    profile.write_text(widths)
    offers = plans(source, root, env)
    code = []
    for width in (2, 8):
        rows = []
        for o in offers:
            group = o['cost']['width']
            commits = 100 if (o['kind'], group) == ('lanes', width) else 0
            rows.append(f"history\t{root}\tc\t{o['entry']}\t{o['kind']}\t{o['index']}\t{group}\t1\t1\t{commits}\t0\t0\t0\n")
        profile.write_text(widths + ''.join(rows))
        selected, = [o for o in plans(source, root, env) if o['disposition'] == 'selected']
        assert (selected['kind'], selected['cost']['width']) == ('lanes', width)
        code.append(emit([BIN/'nativeC', 'export', source, root, 'vive_map'], env))
    # A profile can name two commit widths for the same entry and family ordinal.
    # Changing the selected batch must change the generated loop.
    assert code[0] != code[1]


def guarded_cells():
    source = CORE/'tests/integration/typed_lanes/maps.vive'
    chosen, = [o for o in plans(source, 'copy_cells', None) if o['disposition'] == 'selected']
    variant, = chosen['variants']
    spans = variant['spans']
    assert {s['view']: (s['base'], s['scale'], s['step']) for s in spans} == {
        'src': ('%row', 8, 4), 'dst': ('%first', 4, 4)}
    product, = variant['fittedArithmetic']
    assert product['kind'] == 'scaledIndex'
    assert product['unit'] == 4 and spans[product['span']]['view'] == 'dst'
    marked, = [o for o in plans(source, 'mark_cells', None) if o['disposition'] == 'selected']
    run, = marked['variants']
    assert {site['kind'] for site in run['fittedArithmetic']} == {'scaledIndex'}
    # Both arms retain the cursor bound. Scaling it needs no separate loop.
    for name in ('color_cells', 'relative_cells'):
        chosen, = [o for o in plans(source, name, None) if o['disposition'] == 'selected']
        assert not any(v['wordTests'] for v in chosen.get('variants', []))


if __name__=='__main__':
    with tempfile.TemporaryDirectory() as tmp:
        main(Path(tmp))
        replay_widths(Path(tmp))
        guarded_cells()
