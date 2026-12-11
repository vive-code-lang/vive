#!/usr/bin/env python3
"""Differential native/Wasm numeric-domain fixtures; no application parity claim."""
import ctypes
import json
from pathlib import Path
import random
import subprocess
import sys

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'experiments'))
from compiler import build_program, compile_source
from numeric_checks import check_wasm, must_trap, wasm_fixture


def quotient(a,b):return (abs(a)//abs(b))*(-1 if (a<0)!=(b<0) else 1)


def check_native(path, contracts, rows):
    library = ctypes.CDLL(str(Path(path).resolve()))
    functions = {}
    for contract in contracts:
        name = contract['name']
        symbol = 'bl_fn_' + name
        if not contract['public']:
            if hasattr(library, symbol):
                raise AssertionError(f'{path} leaked private export {symbol}')
            continue
        fn = getattr(library, symbol)
        fn.argtypes = [ctypes.c_longlong] * len(contract['parameters'])
        fn.restype = ctypes.c_bool if contract['result'] == 'bool' else ctypes.c_longlong
        functions[name] = fn

    checks, trapped = 0, set()
    for row in rows:
        fn = functions[row['function']]
        args = row['arguments']
        if row['trap']:
            # Wasm checks every trap. Native samples each entry with and without a negative operand.
            group = (row['function'], any(a < 0 for a in args))
            if group not in trapped:
                must_trap(fn, *args)
                trapped.add(group)
        else:
            actual = fn(*args)
            assert actual == row['expected'], (path, row, actual)
            checks += 1
    return checks, len(trapped)


def main():
    subprocess.run([sys.executable,'-m','unittest','discover','-s','tests','-p','test_numeric_domains.py'],cwd=ROOT,check=True)
    out=ROOT/'experiments/out/domain-verification';out.mkdir(parents=True,exist_ok=True)
    source='''domain Small=-7..7;
domain Wide=-100..100;
pub fn add(a:Small,b:Small)->Small{return a+b;}
pub fn sub(a:Small,b:Small)->Small{return a-b;}
pub fn mul(a:Small,b:Small)->Small{return a*b;}
pub fn div(a:Small,b:Small)->Small{return a/b;}
pub fn rem(a:Small,b:Small)->Small{return a%b;}
pub fn negate(n:Small)->Small{return -n;}
pub fn intermediate(n:Small)->Small{return (n+7)-7;}
pub fn narrow(n:Wide)->Small{return Small(n);}
pub fn lazy(n:Small)->bool{return false && n/0==0;}
pub fn boundary(n:Small)->bool{return n<100;}
'''
    operations=out/'operations.vive';operations.write_text(source)
    cases=[]
    for name,op in [('add',lambda a,b:a+b),('sub',lambda a,b:a-b),('mul',lambda a,b:a*b),('div',quotient),('rem',lambda a,b:a-quotient(a,b)*b)]:
        for a in range(-7,8):
            for b in range(-7,8):
                valid=not(name in ('div','rem') and b==0)
                expected=op(a,b) if valid else None
                cases.append(dict(function=name,arguments=[a,b],expected=expected,trap=not valid or not -7<=expected<=7))
    for n in range(-7,8):
        cases.extend([dict(function='negate',arguments=[n],expected=-n,trap=False),
                      dict(function='intermediate',arguments=[n],expected=n,trap=n>0),
                      dict(function='lazy',arguments=[n],expected=False,trap=False),
                      dict(function='boundary',arguments=[n],expected=True,trap=False)])
    for n in [-101,-100,-8,-7,0,7,8,100,101]:cases.append(dict(function='narrow',arguments=[n],expected=n,trap=not -7<=n<=7))
    rng=random.Random(918);inputs=[0,1,2,10,97,10000]+[rng.randrange(0,10001) for _ in range(40)]
    kernels=[dict(function='kernel',arguments=[n],expected=n*(n-1)*(2*n-1)//6,trap=False) for n in inputs]
    kernels += [dict(function='kernel',arguments=[n],expected=None,trap=True) for n in [-1,10001]]
    channels=[dict(function='kernel',arguments=[n],expected=min(n+1,255),trap=False) for n in range(256)]
    channels += [dict(function='kernel',arguments=[n],expected=None,trap=True) for n in [-1,256]]
    values=[-(1<<63),-(1<<63)+1,-1,0,1,(1<<63)-2,(1<<63)-1]
    counters=[dict(function='merge',arguments=[a,b],expected=((a+b+(1<<63))%(1<<64))-(1<<63),trap=False) for a in values for b in values]
    fixtures=[('operations',operations,cases),('kernel',ROOT/'examples/domains/kernel.vive',kernels),('channel',ROOT/'examples/domains/channel.vive',channels),('counter',ROOT/'examples/domains/counter.vive',counters)]
    programs = {name: compile_source(path.read_text()) for name, path, _ in fixtures}
    artifacts, wasm_fixtures = [], []
    native_checks = native_traps = wasm_checks = 0
    for profile in ['dev', 'size', 'speed']:
        for name, path, rows in fixtures:
            program = programs[name]
            contracts = program.manifest['functions']
            native = build_program(program, 'native', profile, out/f'{name}-{profile}.so')
            checks, traps = check_native(native['artifact'], contracts, rows)
            native_checks += checks
            native_traps += traps

            wasm = build_program(program, 'wasm', profile, out/f'{name}-{profile}.wasm')
            cases = ((r['function'], r['arguments'], None if r['trap'] else r['expected']) for r in rows)
            exports = [f['name'] for f in contracts if f['public']]
            wasm_fixtures.append(wasm_fixture(wasm['artifact'], cases, exports))
            wasm_checks += len(rows)
            artifacts.append(dict(fixture=name, profile=profile, native_bytes=native['bytes'],
                                  wasm_bytes=wasm['bytes'],
                                  interface_fingerprint=program.manifest['interface_fingerprint'],
                                  source_path=str(path.relative_to(ROOT))))
    check_wasm(out, wasm_fixtures, timeout=30)
    git_base=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()
    report=dict(git_base=git_base,scope='Numeric-domain frontend milestone: Linux shared libraries and bare Wasm; no automatic narrow storage, full compiler or database parity claim',native_valid_checks=native_checks,native_sampled_traps=native_traps,wasm_all_case_checks=wasm_checks,profiles=['dev','size','speed'],artifacts=artifacts,semantics=['checked domain arithmetic and signed division/remainder','intermediate overflow preserved','validated incoming ABI values and explicit narrowing','short circuit','full-range explicit wrapping','private helpers excluded from default exports'])
    (ROOT/'docs/vive/results/domain-frontend.json').write_text(json.dumps(report,indent=2)+'\n')
    return report


if __name__ == '__main__':
    print(json.dumps(main(), indent=2))
