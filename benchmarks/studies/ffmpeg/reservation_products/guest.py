"""Count guest instructions in a registered FFmpeg callback, client region or complete command."""
import argparse
from dataclasses import dataclass, field
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from typing import Callable, Mapping, Sequence

FFMPEG = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(FFMPEG))
from reservation_products import studies
from run import Products


@dataclass(frozen=True)
class Region:
    name: str
    flags: tuple[str, ...]

    @classmethod
    def callback(cls, symbol):
        return cls(symbol, ('--collect-atstart=no', '--toggle-collect='+symbol))


CLIENT = Region('client instrumentation', ('--instr-atstart=no',))
PROCESS = Region('complete command', ())


@dataclass(frozen=True)
class Case:
    name: str
    commands: Mapping[str, Sequence]
    region: Region
    units: int
    unit: str
    observe: Callable[[Path], bytes] = Path.read_bytes
    cohorts: Mapping[str, str] = field(default_factory=dict)
    services: tuple[str, ...] = ()
    details: Callable[[Path], dict] | None = None
    recorded_outputs: Mapping[str, Mapping[str, str]] = field(default_factory=dict)


def instructions(profile):
    lines = profile.read_text().splitlines()
    events = next(line.split()[1:] for line in lines if line.startswith('events:'))
    totals = next(line.split()[1:] for line in reversed(lines) if line.startswith('totals:'))
    value = int(totals[events.index('Ir')])
    if value == 0:
        raise RuntimeError(f'Callgrind collected no instructions in {profile}')
    return value


def service_work(profile, services):
    names, calls, costs = {}, {}, {}
    callee = pending = None
    positions, instruction = 1, 0
    for line in profile.read_text().splitlines():
        if line.startswith('positions:'):
            positions = len(line.split())-1
        elif line.startswith('events:'):
            instruction = line.split()[1:].index('Ir')
        elif line.startswith(('fn=', 'cfn=')):
            symbol = line.split('=', 1)[1]
            entry = re.fullmatch(r'\((\d+)\)(?: (.*))?', symbol)
            if entry:
                key, name = entry.groups()
                if name:
                    names[key] = name
                symbol = key
            callee = symbol if line.startswith('cfn=') else None
        elif callee is not None and line.startswith('calls='):
            calls[callee] = calls.get(callee, 0) + int(line.split()[0].split('=')[1])
            pending = callee
            callee = None
        elif pending is not None and line and line[0] in '*+-0123456789':
            fields = line.split()
            if positions+instruction < len(fields):
                costs[pending] = costs.get(pending, 0) + int(fields[positions+instruction])
            pending = None
    counts, instructions = dict.fromkeys(services, 0), dict.fromkeys(services, 0)
    for key, value in calls.items():
        name = names.get(key, key)
        if name in counts:
            counts[name] += value
            instructions[name] += costs.get(key, 0)
    return counts, instructions


def execute(command, output, log):
    with output.open('wb') as stdout, log.open('wb') as stderr:
        run = subprocess.run([str(arg) for arg in command], stdout=stdout, stderr=stderr)
    if run.returncode:
        raise RuntimeError(f'{command[0]} exited {run.returncode}\n{log.read_text(errors="replace")[-2500:]}')


def measure(case, directory, valgrind):
    expected, arms = {}, {}
    for arm, command in case.commands.items():
        out = directory/case.name/arm
        out.mkdir(parents=True, exist_ok=True)
        native, measured, profile = out/'native.out', out/'instrumented.out', out/'callgrind.out'
        execute(command, native, out/'native.err')
        execute([valgrind, '--tool=callgrind', *case.region.flags, '--callgrind-out-file='+str(profile),
                 '--log-file='+str(out/'valgrind.log'), *command], measured, out/'instrumented.err')
        observation = case.observe(native)
        if case.recorded_outputs:
            observed = {mode: hashlib.sha256(path.read_bytes()).hexdigest()
                        for mode, path in [('native', native), ('instrumented', measured)]}
            if observed != case.recorded_outputs[arm]:
                raise RuntimeError(f'{case.name}/{arm} differs from its recorded complete output: {observed}')
        elif case.observe(measured) != observation:
            raise ValueError(f'instrumented output differs for {case.name}/{arm}')
        cohort = case.cohorts.get(arm, 'matched')
        if expected.setdefault(cohort, observation) != observation:
            raise ValueError(f'complete output differs in {case.name}/{cohort} for {arm}')
        ir = instructions(profile)
        arms[arm] = {'guest_instructions':ir, 'guest_instructions_per_unit':ir/case.units,
                     'output_bytes':native.stat().st_size, 'comparable_cohort':cohort}
        if case.services:
            calls, costs = service_work(profile, case.services)
            arms[arm].update(service_calls=calls, service_guest_instructions=costs)
        if case.details:
            arms[arm]['observations'] = case.details(native)
    return {'name':case.name, 'region':case.region.name, 'units':case.units, 'unit':case.unit, 'arms':arms}


def named(values):
    return {name:Path(path).resolve() for name, path in (v.split('=', 1) for v in values)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('family')
    parser.add_argument('--cache', type=Path, default=os.environ.get('VIVE_FFMPEG_CACHE', FFMPEG.parents[2]/'.research-cache/ffmpeg'))
    parser.add_argument('--sources', type=Path)
    parser.add_argument('--arm', action='append', default=[], metavar='NAME=PROGRAM')
    parser.add_argument('--input', action='append', default=[], metavar='NAME=PATH')
    parser.add_argument('--case', action='append', default=[])
    parser.add_argument('--all', action='store_true', help='run every registered scope including full films')
    parser.add_argument('--cpu', type=int)
    parser.add_argument('--valgrind', default='valgrind')
    parser.add_argument('--artifacts', type=Path)
    args = parser.parse_args()
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    study = studies()[args.family]
    selected = set(args.case or (() if args.all else study.manifest['default_counters']))
    cache = Path(args.cache).resolve()
    products = Products(cache, named(args.arm), named(args.input), args.sources, selected)
    with tempfile.TemporaryDirectory() as temporary:
        root = (args.artifacts or Path(temporary)).resolve()
        root.mkdir(parents=True, exist_ok=True)
        cases = study.driver().guest_cases(study, products, root)
        if selected:
            unknown = selected-{case.name for case in cases}
            if unknown:
                parser.error('unknown cases: '+', '.join(sorted(unknown)))
            cases = [case for case in cases if case.name in selected]
        rows = [measure(case, root, args.valgrind) for case in cases]
        report = {'study':study.id, 'tool':subprocess.check_output([args.valgrind, '--version'], text=True).strip(),
                  'cpu':args.cpu, 'cases':rows}
        (root/'report.json').write_text(json.dumps(report, indent=2)+'\n')
        print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
