"""Compare remaining-distance planning and complete C export on prepared Core trees."""
from pathlib import Path
import os
import platform
import random
import shutil
import statistics
import subprocess
import time

from benchmarks.measure import median_interval
from benchmarks.studies.core.pass_actor import build

HERE = Path(__file__).resolve().parent
FIXTURE = 'core/tests/integration/checked_optimizer/accesses.vive'
# Source, procedure for the pass clock, public entry for the whole compiler.
CASES = {
    'record-field': (FIXTURE, 'record_field', 'record_field'),
    'record-margin': (FIXTURE, 'record_margin', 'record_margin'),
    'png-copy': ('ports/ffmpeg/png_encode.vive', 'png_encode_copy_row', 'png_encode_row'),
}


def compare(args, out):
    if args.list_cases:
        return list(CASES)
    if not args.before_core or not args.core:
        raise ValueError('distance requires --before-core and --core pointing to built Core trees')
    cores = {'before': args.before_core.resolve(), 'after': args.core.resolve()}
    phases = ('pass', 'compiler') if args.phase in ('all', 'costs') else (args.phase,)
    if set(phases) - {'pass', 'compiler'}:
        raise ValueError('distance supports pass and compiler clocks')
    actors = {}
    if 'pass' in phases:
        source = (HERE / 'DistancePass.lean').read_text()
        for arm, core in cores.items():
            actors[arm] = build(args.cache / 'distance' / arm, core, package='distance_benchmark',
                                module='DistancePass', program='distancePass', source=source, lake=args.lake)
    if args.prepare_only:
        return {arm: str(actor) for arm, actor in actors.items()}
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    issuers = {}
    if 'compiler' in phases:
        # A worktree path alone can change macOS process-launch time. Give
        # both binaries the same directory depth and basename outside the clock.
        for arm, core in cores.items():
            issuer = out / 'issuers' / arm / 'nativeC'
            issuer.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(core / '.lake/build/bin/nativeC', issuer)
            issuers[arm] = issuer
    seed = args.seed if args.seed is not None else 20261102
    rng = random.Random(seed)
    rounds, pairs = (512, 32) if args.full else (128, 8)
    rows, cells = [], []
    for case in args.case or CASES:
        path, proc, entry = CASES[case]
        path = args.repo.resolve() / path
        for phase in phases:
            commands = {arm: ([actors[arm], path, proc, str(rounds)] if phase == 'pass' else
                              [issuers[arm], 'export', path, entry, 'vive_probe'])
                        for arm in cores}
            orders = [list(cores), list(reversed(cores))] * (pairs // 2)
            rng.shuffle(orders)
            ratios = []
            for trial, order in enumerate([list(cores), *orders]):
                values = {}
                for arm in order:
                    start = time.perf_counter_ns()
                    result = subprocess.run(commands[arm], check=True, stdout=subprocess.PIPE if phase == 'pass'
                                            else subprocess.DEVNULL)
                    elapsed = time.perf_counter_ns() - start
                    certificates = None
                    if phase == 'pass':
                        elapsed, score = map(int, result.stdout.split())
                        certificates = score // rounds
                        elapsed /= rounds
                    values[arm] = elapsed
                    rows.append(dict(case=case, phase=phase, arm=arm, trial=trial, ns=elapsed,
                                     certificates=certificates))
                if trial:
                    ratios.append(values['after'] / values['before'])
            cells.append(dict(case=case, phase=phase, median_ratio=statistics.median(ratios),
                              interval95=median_interval(ratios)))
    revisions = {arm: subprocess.check_output(['git', '-C', core, 'rev-parse', 'HEAD'], text=True).strip()
                 for arm, core in cores.items()}
    return dict(stage='distance', host=platform.platform(), revisions=revisions,
                seed=seed, cpu=args.cpu, rounds=rounds,
                pairs=pairs, cells=cells, observations=rows)
