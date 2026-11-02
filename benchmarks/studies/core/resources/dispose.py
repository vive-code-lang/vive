#!/usr/bin/env python3
"""Dispose original slot chains and branching resources on a real 128 KiB pthread stack."""
import argparse
import gzip
import json
from pathlib import Path
import re
import resource
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(ROOT))
from benchmarks.studies.core.resources.issuer import Issuer, elf
EXPORTS = {'deep': ('chain_drop', 'vive_chain_drop'), 'manual': ('chain_drop', 'vive_chain_drop'),
           'mixed': ('mixed', 'vive_mixed')}
STACK = 128 * 1024


def run_client(exe, args):
    def no_core_file():
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    return subprocess.run([exe, *map(str, args)], capture_output=True, preexec_fn=no_core_file)


def inspect_unit(directory, compiler, opt, unit, core):
    obj = directory / f'{compiler}-{opt}.o'
    subprocess.run([compiler, '-' + opt, '-ffunction-sections', '-fdata-sections', '-fstack-usage',
                    '-I', core / 'runtime', '-c', unit, '-o', obj], check=True)
    return dict(compiler=compiler, optimization=opt, generated_c_bytes=unit.stat().st_size,
                static_stack=obj.with_suffix('.su').read_text().splitlines(), **elf(obj))


def observe(core, name, out, args):
    issuer = Issuer(core.resolve())
    depth = 262144 if args.full else (32 if args.check_only else 8192)
    rows = []
    compilers = ['clang-18', 'gcc'] if args.profile == 'both' else [args.profile]
    oracle = gzip.decompress((HERE / 'mixed-order.txt.gz').read_bytes())
    for fixture, (procedure, symbol) in EXPORTS.items():
        directory = out / fixture
        unit = issuer.export(HERE / (fixture + '.vive'), procedure, symbol, directory)
        for cc in compilers:
            sizes = [inspect_unit(directory, cc, opt, unit, core) for opt in (('O2', 'Os') if args.full else ('O2',))]
            exe = directory / (cc + '-host')
            host = HERE / ('mixed_host.c' if fixture == 'mixed' else 'host.c')
            subprocess.run([cc, '-O2', '-pthread', '-I', core / 'runtime', f'-DPROGRAM="{unit}"', host, '-o', exe], check=True)
            observations = []
            if fixture == 'mixed':
                branching = run_client(exe, [0]); branching.check_returncode()
                if branching.stdout != oracle:
                    raise ValueError(f'{name}/{cc}: branching disposal changed the ordered marker/free trace')
                observations.append(dict(shape='12 branching trees', ordered_trace_lines=len(oracle.splitlines()),
                                         rounds=[line for line in branching.stdout.decode().splitlines() if line.startswith('round ')]))
            stack_depth = 8192 if name == 'original' and fixture == 'deep' and not args.check_only else depth
            process = run_client(exe, [stack_depth] if fixture == 'mixed' else [stack_depth, STACK])
            allowed = (0, -11) if name == 'original' and fixture != 'manual' else (0,)
            if process.returncode not in allowed:
                raise RuntimeError((name, fixture, cc, process.returncode, process.stderr.decode()))
            stdout, stderr = process.stdout.decode(), process.stderr.decode()
            counts = {k: int(v) for k, v in re.findall(r'(returned|allocated|released|freed|stable-markers)[= ](\d+)', stdout)}
            observations.append(dict(shape='chain', depth=stack_depth, stack_bytes=STACK, status=process.returncode,
                                     counts=counts, stderr=stderr.strip()))
            rows.append(dict(arm=name, compiler=cc, fixture=fixture, sizes=sizes, observations=observations))
    return dict(arm=name, revision=issuer.revision, rows=rows)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--core', type=Path, default=ROOT / 'core')
    ap.add_argument('--before-core', type=Path)
    ap.add_argument('--original-core', type=Path, help='stock historical compiler at 61fe950a3')
    ap.add_argument('--fixed-core', type=Path, help='bounded historical compiler at d9cffebdd')
    ap.add_argument('--profile', choices=('clang-18', 'gcc', 'both'), default='clang-18')
    ap.add_argument('--full', action='store_true', help='262,144-node chains and both original object optimization settings')
    ap.add_argument('--check-only', action='store_true')
    ap.add_argument('--artifacts', type=Path)
    ap.add_argument('--report', type=Path)
    args = ap.parse_args()
    with tempfile.TemporaryDirectory(prefix='vive-disposal-') as scratch:
        out = (args.artifacts or Path(scratch)).resolve(); out.mkdir(parents=True, exist_ok=True)
        arms = [('original', args.original_core), ('fixed', args.fixed_core), ('before', args.before_core), ('after', args.core)]
        result = dict(study='core-recursive-disposal', check_only=args.check_only,
                      issuers=[observe(core, name, out / name, args) for name, core in arms if core])
        report = json.dumps(result, indent=2) + '\n'
        if args.report:
            args.report.write_text(report)
        else:
            print(report, end='')

if __name__ == '__main__':
    main()
