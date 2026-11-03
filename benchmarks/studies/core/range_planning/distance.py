"""Paired clocks for checked word passes and complete C export."""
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
    'weakening-loop': (FIXTURE, 'weakening_loop', 'weakening_loop'),
    'word-only': (FIXTURE, 'word_distance', 'word_distance'),
    'chained-field': (FIXTURE, 'chained_field', 'chained_field'),
    'limited-loop': ('core/bench/optimizer/remaining-bounds/limits.vive', 'limited', 'limited'),
    'png-copy': ('ports/ffmpeg/png_encode.vive', 'png_encode_copy_row', 'png_encode_row'),
}


def compare(args, out):
    cases = CASES
    module, metric = 'DistancePass', 'checks_proved'
    if args.stage in ('identity', 'ssa'):
        cases = {'record-field': CASES['record-field'], 'png-copy': CASES['png-copy'],
                 'record-copy-join': (FIXTURE, 'record_copy_join', 'record_copy_join'),
                 'selected-copies': (FIXTURE, 'selected_copies', 'selected_copies'),
                 'av1-header': ('ports/ffmpeg/av1_obu/header.vive', 'av1_sized_obu_header', 'av1_sized_obu_header')}
        if args.stage == 'ssa':
            cases.update({'copied-call': (FIXTURE, 'copied_call', 'copied_call'),
                          'loop-snapshot': (FIXTURE, 'loop_snapshot', 'loop_snapshot'),
                          'limited-loop': CASES['limited-loop'],
                          'sha256-compress': ('ports/defradb/sha256/sha256.vive', 'sha256_compress', 'sha256_update')})
        module, metric = 'WordPass', 'remaining_comparisons'
    if args.list_cases:
        return list(cases)
    if not args.before_core or not args.core:
        raise ValueError(f'{args.stage} requires --before-core and --core pointing to built Core trees')
    cores = {'before': args.before_core.resolve(), 'after': args.core.resolve()}
    phases = ('pass', 'compiler') if args.phase in ('all', 'costs') else (args.phase,)
    if set(phases) - {'pass', 'compiler'}:
        raise ValueError(f'{args.stage} supports pass and compiler clocks')
    actors = {}
    if 'pass' in phases:
        for arm, core in cores.items():
            actor_module = 'SSAWordPass' if args.stage == 'ssa' and (core/'Vive/Core/SSA/Build.lean').is_file() else module
            source = (HERE / (actor_module + '.lean')).read_text()
            dependencies = {'WordClock': (HERE / 'WordClock.lean').read_text()} if module == 'WordPass' else {}
            if module == 'DistancePass':
                observer = 'GapObserver' if (core/'Vive/Core/Difference/Plan.lean').is_file() else 'HistoricalGapObserver'
                dependencies['GapObserver'] = (HERE / (observer + '.lean')).read_text()
            program = 'ssaWordPass' if actor_module == 'SSAWordPass' else actor_module[0].lower() + actor_module[1:]
            actors[arm] = build(args.cache / args.stage / arm, core, package=f'{args.stage}_benchmark',
                                module=actor_module, program=program, source=source, lake=args.lake,
                                dependencies=dependencies)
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
    for case in args.case or cases:
        path, proc, entry = cases[case]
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
                    score_per_round = None
                    stats = {}
                    if phase == 'pass':
                        timing, observed, *counters = result.stdout.decode().split()
                        elapsed, score = int(timing), int(observed)
                        if module == 'DistancePass':
                            edges, visits = map(int, counters[:2])
                            sites = [] if counters[2] == '-' else list(map(int, counters[2].split(',')))
                            stats = dict(proved_pcs=sites, projected_edges=edges if edges >= 0 else None,
                                         worklist_visits=visits if visits >= 0 else None)
                        score_per_round = score // rounds
                        elapsed /= rounds
                    values[arm] = elapsed
                    rows.append(dict(case=case, phase=phase, arm=arm, trial=trial, ns=elapsed,
                                     **{metric: score_per_round}, **stats))
                if trial:
                    ratios.append(values['after'] / values['before'])
            cells.append(dict(case=case, phase=phase, median_ratio=statistics.median(ratios),
                              interval95=median_interval(ratios)))
    revisions = {arm: subprocess.check_output(['git', '-C', core, 'rev-parse', 'HEAD'], text=True).strip()
                 for arm, core in cores.items()}
    return dict(stage=args.stage, host=platform.platform(), revisions=revisions,
                seed=seed, cpu=args.cpu, rounds=rounds,
                pairs=pairs, cells=cells, observations=rows)
