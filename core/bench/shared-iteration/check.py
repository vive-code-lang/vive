"""Compare anchored iterators with Rust collections and the checked interpreter."""
import argparse
import itertools
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]
sys.path.insert(0, str(CORE.parent))
from core.bench.host_oracle import packed_words
from core.tests.integration.reference_cases import Call, check_calls, native_rows

MASK = 2**64 - 1
SENTINEL = MASK - 1
SEQUENCES = ('deque', 'list')
FAMILIES = (*SEQUENCES, 'map', 'set')


def build(name, tmp, trace, sanitize):
    flags = ['-fsanitize=address,undefined', '-fno-sanitize-recover=all',
             '-fno-omit-frame-pointer'] if sanitize else []
    if trace:
        flags.append('-DTRACE')
    exe = tmp / (name + ('-trace' if trace else '-normal'))
    subprocess.run([os.getenv('CC', 'cc'), '-O2', '-std=c11', *flags, '-I', CORE/'runtime',
                    '-I', tmp, HERE/'host.c', '-o', exe], check=True)
    return exe


def functional(name, exe, rust):
    cases = []
    for n in (0, 1, 3, 4, 5, 9, 17, 33, 65, 127):
        for reserve in sorted({0, n, 4*n}):
            edits = (0,1,n//2,n+2) if name in SEQUENCES else (0,1)
            masks = (0,MASK,0xaaaaaaaaaaaaaaaa,0x7149) if name in SEQUENCES else (0,)
            for edit, mask, limit in itertools.product(sorted(set(edits)), masks, sorted({0,1,n//2,n,n+3})):
                cases.append((n,reserve,edit,mask,limit,0))
    native = native_rows(exe, [(*c,-1) for c in cases])
    oracle = native_rows(rust, cases, name)
    full = {}
    records = []
    frames = []
    for c, got, control in zip(cases,native,oracle,strict=True):
        n,reserve,edit,mask,limit,_=c
        ok, rows, left, held, *raw = map(int,got.split())
        assert ok and len(raw)==3*rows, (c,got)
        visits = [tuple(raw[i:i+3]) for i in range(0,len(raw),3)]
        want = list(map(int,control.split()))
        if name in SEQUENCES:
            assert raw==want and rows==min(n,limit) and left==n-rows, (c,got,want)
            assert held==(edit%n if n else MASK), (c,held)
        else:
            resident = list(zip(want[::2],want[1::2],strict=True))
            assert rows==min(len(resident),limit) and left==len(resident)-rows, (c,got)
            assert [r[2] for r in visits]==list(range(len(resident)-1,left-1,-1)), (c,got)
            key=(n,reserve,edit)
            if rows==len(resident):
                assert sorted((k,g) for k,g,_ in visits)==resident, (c,got,resident)
                full[key]=visits
            records.append((key,visits,held))
        size = n * 24 + 5
        image = packed_words(raw).ljust(size, b"\xb9")
        frames.append(Call(name + "_history", (*c, "hex:" + "b9" * size),
                           [rows, left, held], after=image, fuel=2_000_000))
    if name not in SEQUENCES:
        for key,visits,held in records:
            whole=full[key]
            assert visits==whole[:len(visits)] and held==(whole[0][0] if whole else MASK), (key,visits,held)
    return frames


def custody(name, exe):
    count=0
    for n,reserve,edit in itertools.product((0,1,5,12,20),(0,16),(0,1)):
        base=(n,reserve,edit,0xaaaa,n+1)
        def observe(mode,denials):
            return native_rows(exe,[(*base,mode,d) for d in denials])
        taken=observe(1,[-1])[0].split(' | ')[1].split()
        attempts=int(taken[2])
        denies=[-1,*range(attempts+1)]
        regular=observe(0,denies)
        setup=observe(1,denies)
        fault=observe(2,denies)
        for deny,walk,build,abort in zip(denies,regular,setup,fault,strict=True):
            status,trace=walk.split(' | ')
            base_state,base_trace=build.split(' | ')
            crash,crash_trace=abort.split(' | ')
            assert trace==base_trace, (name,base,deny,trace,base_trace)
            # All three paths release the same original payloads exactly once.
            assert trace.split()[2:]==crash_trace.split()[2:], (name,base,deny,trace,crash_trace)
            assert status.split()[0]==base_state.split()[0], (name,base,deny)
            assert int(crash.split()[0])==(int(status.split()[0]) and n==0), (name,base,deny,crash)
            if int(status.split()[0])==0:
                assert list(map(int,status.split()[1:]))==[SENTINEL]*3
            count+=1
    return count


def rejections(native, tmp):
    imports = {"deque": ("owned_deque", "Deque<word>"), "list": ("linked_list", "LinkedList<word>"),
               "map": ("owned_hash_map", "HashMap<word,word>"), "set": ("owned_hash_set", "HashSet<word>")}
    count = 0
    for name, (module, typ) in imports.items():
        items = "item value" if name == "map" else "item"
        symbols = [typ.split("<")[0], name + "_iter", name + "_iter_next"]
        if name == "map":
            symbols += ["map_keys", "map_keys_next", "map_values_next"]
        prefix = f"import std.{module} ({', '.join(symbols)})\n"
        def check(label, body, reason):
            nonlocal count
            path = tmp / (label + ".vive")
            path.write_text(prefix + body)
            err = subprocess.run([native, "export", path, "bad", "vive_bad"], capture_output=True, text=True)
            assert err.returncode == 1 and reason in err.stderr, (name, label, err.stderr)
            count += 1

        def probe(opened, step, outputs):
            check("wrong-root", f"""pub fn bad(a:&{typ}, b:&{typ})
  using it := {opened}(a)?
  invoke {step} b it {outputs} ?
""", "different view")
            check("live-item", f"""pub fn bad(take one:{typ}) -> seen:word
  using on fail one
  let item:&word
  a := &one
  using it := {opened}(a)?
    invoke {step} a it {outputs} ?
  drop a
  drop one
  seen = item
""", "live read span or reference")
        probe(name + "_iter", name + "_iter_next", items)
        if name == "map":
            probe("map_keys", "map_keys_next", "item")
            check("projection-kind", f"""pub fn bad(a:&{typ})
  using it := map_keys(a)?
  invoke map_values_next a it value ?
""", "MapOnlyValues")
    return count


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--sanitize',action='store_true')
    p.add_argument('--native',type=Path,default=CORE/'.lake/build/bin/nativeC')
    p.add_argument('--lean-core',type=Path,default=CORE)
    a=p.parse_args()
    with tempfile.TemporaryDirectory() as d:
        tmp=Path(d)
        rust=tmp/'oracle'
        subprocess.run([os.getenv('RUSTC', 'rustc'), '--edition=2021', '-O',
                        HERE/'oracle.rs', '-o', rust], check=True)
        for name in FAMILIES:
            src = HERE / (name + '.vive')
            unit = subprocess.check_output([a.native, 'export', src, name + '_history', 'vive_walk'])
            (tmp / 'unit.c').write_bytes(unit)
            frames = functional(name, build(name, tmp, False, a.sanitize), rust)
            check_calls(src, frames, a.lean_core)
            trace = custody(name, build(name, tmp, True, a.sanitize))
            print(f'{name}: {len(frames)} Rust/native and Reference frames, '
                  f'{trace} allocation, fault and drop histories', flush=True)
        print(f'{rejections(a.native,tmp)} cross-root or live-item uses rejected',flush=True)


if __name__=='__main__':
    main()
