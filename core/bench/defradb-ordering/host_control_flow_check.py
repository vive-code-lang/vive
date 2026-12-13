"""Small deterministic differential test for Rust host control-flow lowering."""
from pathlib import Path
import json
import random
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[1]


def main():
    rng = random.Random(957)
    with tempfile.TemporaryDirectory(prefix='vive-host-cfg-') as tmp:
        work = Path(tmp)
        cases = []
        for k in range(160):
            n = rng.randrange(4, 10)
            ops = []
            for j in range(n):
                if rng.random() < .25:
                    ops.append(('add', rng.randrange(7), j+1))
                else:
                    ops.append(('test', rng.randrange(13), j+1, rng.randrange(n+1)))
            source = ['pub proc review in result:word tick:word out?:word ok = out err =', '  jump L0']
            for j, op in enumerate(ops):
                source += [f'L{j}:', '  add tick tick 1', f'  le tick 16 -> B{j} L{n}', f'B{j}:']
                if op[0] == 'add':
                    source += [f'  add result result {op[1]}', f'  jump L{op[2]}']
                else:
                    source += [f'  lt result {op[1]} -> L{op[2]} L{op[3]}']
            source += [f'L{n}:', '  set out result', '  return ok', 'end']
            path = work / f'flow{k}.vive'
            path.write_text('\n'.join(source)+'\n')
            cases.append((path, ops))
        entries = [arg for path, _ in cases for arg in (str(path), 'review', str(path)+'.rs')]
        subprocess.run([str(CORE/'tools/rust_host.py'), 'export-many', *entries], cwd=CORE, check=True)
        source, tests = [], []
        admitted = 0
        for path, ops in cases:
            generated = Path(str(path)+'.rs')
            admitted += 1
            name = path.stem
            source.append(f'mod {name} {{ include!("{generated}"); }}')
            for value in [0,1,2,4,5,7,8,12,13,19,100,2**64-1]:
                for initial_tick in [0,16,2**64-2]:
                    result, tick, pc = value, initial_tick, 0
                    while pc < len(ops):
                        tick = (tick + 1) % 2**64
                        if tick > 16:
                            break
                        op = ops[pc]
                        if op[0] == 'add':
                            result = (result + op[1]) % 2**64
                            pc = op[2]
                        else:
                            pc = op[2] if result < op[1] else op[3]
                    tests.append(f'assert_eq!({name}::evaluate({value}u64,{initial_tick}u64),Some({result}u64),"{name} {value} {initial_tick}");')
        source += ['fn main() {', *tests, '}']
        program = work / 'main.rs'
        program.write_text('\n'.join(source))
        # No optimization is needed for this semantic check.
        subprocess.run([CORE / "tools/rust_host.py", "rustc", '--edition=2021','-Awarnings',str(program),'-o',str(work/'run')],check=True)
        subprocess.run([str(work/'run')],check=True)
        report = dict(generated=160, admitted=admitted, rejected=160-admitted, assertions=len(tests), result='passed')
        print(json.dumps(report))

if __name__ == '__main__':
    main()
