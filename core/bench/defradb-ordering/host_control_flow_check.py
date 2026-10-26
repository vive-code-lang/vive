"""Small deterministic differential test for HostLeaf control-flow lowering."""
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
            source = ['proc review in result:word tick:word ok result:word err result:word', '  jump L0']
            for j, op in enumerate(ops):
                source += [f'L{j}:', '  add tick tick 1', f'  le tick 16 -> B{j} L{n}', f'B{j}:']
                if op[0] == 'add':
                    source += [f'  add result result {op[1]}', f'  jump L{op[2]}']
                else:
                    source += [f'  lt result {op[1]} -> L{op[2]} L{op[3]}']
            source += [f'L{n}:', '  return ok', 'end']
            path = work / f'flow{k}.vive'
            path.write_text('\n'.join(source)+'\n')
            cases.append((path, ops))
        driver = work / 'Review.lean'
        driver.write_text((CORE / 'bench/defradb-ordering/HostLeaf.lean').read_text().split('\ndef main (args : List String)')[0] + '''
def main (args : List String) : IO UInt32 := do
  for name in args do
    match HostLeaf.compile (← IO.FS.readFile name) "review" with
    | .ok code => IO.FS.writeFile (name ++ ".rs") code
    | .error err => IO.eprintln s!"{name}: {err}"
  return 0
''')
        rendered = subprocess.run(['lake','env','lean','--run',str(driver),*(str(p) for p,_ in cases)], cwd=CORE, text=True, capture_output=True, check=True)
        source, tests = [], []
        admitted = 0
        for path, ops in cases:
            generated = Path(str(path)+'.rs')
            if not generated.exists():
                continue
            admitted += 1
            name = path.stem
            source.append(f'mod {name} {{ include!("{generated}"); pub struct Test; impl Host for Test {{}} }}')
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
                    tests.append(f'assert_eq!({name}::evaluate::<{name}::Test>({value}u64,{initial_tick}u64),(true,{result}u64),"{name} {value} {initial_tick}");')
        source += ['fn main() {', *tests, '}']
        program = work / 'main.rs'
        program.write_text('\n'.join(source))
        # No optimization is needed for this semantic check.
        subprocess.run(['rustc','--edition=2021','-Awarnings',str(program),'-o',str(work/'run')],check=True)
        subprocess.run([str(work/'run')],check=True)
        report = dict(generated=160, admitted=admitted, rejected=160-admitted, assertions=len(tests), result='passed')
        print(json.dumps(report))

if __name__ == '__main__':
    main()
