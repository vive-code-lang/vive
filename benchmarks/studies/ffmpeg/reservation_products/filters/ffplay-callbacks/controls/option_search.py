"""Apply the bounded byte-search control to the registered, source-issued FFplay player."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def run(argv, *, cwd=None, env=None):
    return subprocess.run(argv, cwd=cwd, env=env, capture_output=True, check=True).stdout


def relink(receipt, role, provider, target, source=None):
    recipe = receipt['commands']['parse']
    compile_args = recipe['compile'].copy()
    link_args = recipe['link'].copy()
    obj = target.with_suffix('.o')
    compile_args[compile_args.index('-o') + 1] = str(obj)
    compile_args[compile_args.index('-MF') + 1] = str(obj.with_suffix('.d'))
    compile_args[compile_args.index('-I' + receipt['provider'])] = '-I' + str(provider)
    if source is not None:
        original = next(i for i, arg in enumerate(compile_args) if arg.endswith('/actors/options.c'))
        compile_args[original] = str(source)
    link_args[link_args.index(str(role / 'parse.o'))] = str(obj)
    link_args[link_args.index('-o') + 1] = str(target)
    run(compile_args, cwd=receipt['sdk'])
    run(link_args, cwd=receipt['sdk'])


def compare(cache, output, origin):
    products = cache / 'historical/reservation-products/ffplay-callbacks' / origin
    role = products / 'options-selected'
    receipt = json.loads((role / 'receipt.json').read_text())
    issued = Path(receipt['provider'])
    dest = output / origin
    dest.mkdir(parents=True, exist_ok=True)
    repaired = dest / 'provider'
    shutil.copytree(issued, repaired, dirs_exist_ok=True)
    run(['git', 'apply', HERE / 'option-byte-find.patch'], cwd=repaired)

    scan = dest / 'check-byte-find.c'
    scan.write_text('int ffplay_scan_source_main(int, char **);\n#define main ffplay_scan_source_main\n'
                    + f'#include "{role}/source/fftools/ffplay.c"\n#undef main\n'
                    + (HERE / 'check-byte-find.c').read_text())
    env = os.environ | {'SDL_VIDEODRIVER': 'dummy', 'SDL_AUDIODRIVER': 'dummy', 'SDL_RENDER_DRIVER': 'software'}
    checks = {}
    for label, provider in [('selected', issued), ('memchr', repaired)]:
        program = dest / (label + '-scan')
        relink(receipt, role, provider, program, scan)
        checks[label] = run([program], env=env).decode().strip()

    controlled = dest / 'memchr-parse'
    relink(receipt, role, repaired, controlled)
    players = {'stock': products / 'options-stock/parse', 'selected': role / 'parse', 'memchr': controlled}
    witnesses = {}
    for mode in ('ownership', 'selectors', 'guard'):
        results = [run([player, mode], env=env) for arm, player in players.items() if mode != 'guard' or arm != 'stock']
        if len(set(results)) != 1:
            raise ValueError(f'{origin} {mode} differs between players')
        (dest / (mode + '.txt')).write_bytes(results[0])
        witnesses[mode] = len(results[0])

    counts = {}
    for case in ('input', 'format', 'codec', 'long', 'valid-long'):
        counts[case] = {}
        for arm, player in players.items():
            data = run([sys.executable, HERE.parents[1] / 'marked.py', 'request', player, 'cost', case, '256'], env=env)
            counts[case][arm] = json.loads(data)['guest_instructions']
    return {'private_search_checks': checks, 'complete_registered_witness_bytes': witnesses, 'marked_guest_instructions': counts}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cache', required=True, type=Path)
    parser.add_argument('--output', required=True, type=Path)
    parser.add_argument('--origin', choices=('git', 'official'), action='append')
    args = parser.parse_args()
    result = {origin: compare(args.cache.resolve(), args.output.resolve(), origin) for origin in args.origin or ('git', 'official')}
    (args.output / 'result.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, indent=2))
