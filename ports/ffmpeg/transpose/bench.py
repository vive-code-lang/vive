"""Qualify and optionally time the registered FFmpeg transpose graph, single-threaded."""
import argparse
import csv
from datetime import datetime, timezone
import itertools
import json
import os
from pathlib import Path
import platform
import random
import shlex
import statistics
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'upstream'))
from avclient import client_link

FFMPEG_REVISION = '239f2c733de417201d7ad3b3b8b0d9b63285b2b1'
CASES = tuple(itertools.product(('rgb24', 'rgba', 'yuv420p'), ((321, 183), (1280, 720)), ('clock', 'cclock')))
ARMS = ('stock', 'vive')


def utc():
    return datetime.now(timezone.utc).isoformat()


def compile_client(build, exe):
    command = client_link(build)
    i = command.index('ffprobe_g')
    command[i:i+1] = [str(exe), '-std=c11', '-O3', '-I', str(build), '-I', str((build/'src').resolve()), str(HERE/'bench.c')]
    subprocess.run(command, cwd=build, check=True)
    return command


def configurations(versions):
    options = {arm: set(shlex.split(banner[2].removeprefix('configuration: '))) for arm,banner in versions.items()}
    # The candidate may add only the feature, license permission and header/archive search directories.
    def treatment(option):
        if option in ('--enable-libvive-transpose', '--enable-version3'):
            return True
        for prefix, flag in (('--extra-cflags=', '-I'), ('--extra-ldflags=', '-L')):
            if option.startswith(prefix):
                extras = shlex.split(option.removeprefix(prefix))
                return bool(extras) and all(value.startswith(flag) for value in extras)
        return False
    stock_only = options['stock'] - options['vive']
    candidate_only = options['vive'] - options['stock']
    if stock_only or any(not treatment(option) for option in candidate_only):
        raise ValueError(f'unmatched build options: stock={sorted(stock_only)}, candidate={sorted(candidate_only)}')
    return sorted(candidate_only)


def workload(exe, case, iterations):
    fmt, (w, h), direction = case
    return [str(exe), fmt, str(w), str(h), direction, str(iterations)]


def active_bytes(case):
    fmt, (w, h), _ = case
    return w*h + 2*((w+1)//2)*((h+1)//2) if fmt == 'yuv420p' else w*h*(3 if fmt == 'rgb24' else 4)


def qualify(exes, tmp):
    receipts = []
    for case in CASES:
        fmt, (w, h), direction = case
        files = [tmp / f'{arm}.raw' for arm in ARMS]
        for arm, path in zip(ARMS, files):
            with path.open('wb') as f:
                subprocess.run(workload(exes[arm], case, 0), stdout=f, check=True)
        n = 2*active_bytes(case)
        if files[0].stat().st_size != n or files[0].read_bytes() != files[1].read_bytes():
            raise RuntimeError(f'{case}: two full output frames differ between arms')
        receipts.append(dict(format=fmt, width=w, height=h, direction=direction, frames=2, visible_bytes=n))
    return receipts


def measure(exes, options):
    rng = random.Random(options.seed)
    # Each cell occurs once per block, with the first arm balanced exactly within each cell.
    orders = {case: rng.sample([0, 1] * (options.blocks//2), options.blocks) for case in CASES}
    pairs = {case: [] for case in CASES}
    fields = ('sequence', 'block', 'within_pair', 'arm', 'format', 'width', 'height', 'direction', 'frames', 'elapsed_ns')
    sequence = 0
    with (options.out / 'samples.tsv').open('x', newline='') as f:
        writer = csv.writer(f, delimiter='\t', lineterminator='\n')
        writer.writerow(fields)
        for b in range(options.blocks):
            for case in rng.sample(CASES, len(CASES)):
                fmt, (w, h), direction = case
                frames = max(4, (options.pixels_per_sample + w*h - 1) // (w*h))
                pair = {}
                for pos in (0, 1):
                    arm = ARMS[orders[case][b] ^ pos]
                    ns = int(subprocess.check_output(workload(exes[arm], case, frames), text=True))
                    if ns <= 0:
                        raise ValueError(f'{case} {arm}: invalid measured interval {ns}')
                    writer.writerow((sequence, b, pos, arm, fmt, w, h, direction, frames, ns)); f.flush()
                    pair[arm] = ns/frames
                    sequence += 1
                pairs[case].append(pair)
    summary = []
    for (fmt, (w, h), direction), blocks in pairs.items():
        ratios = [p['vive']/p['stock'] for p in blocks]
        quartiles = statistics.quantiles(ratios, n=4, method='inclusive')
        summary.append(dict(format=fmt, width=w, height=h, direction=direction, pairs=len(blocks),
                            stock_ms_frame=statistics.median(p['stock'] for p in blocks)/1e6,
                            vive_ms_frame=statistics.median(p['vive'] for p in blocks)/1e6,
                            vive_over_stock=statistics.median(ratios), ratio_iqr=[quartiles[0], quartiles[2]]))
    return sequence, summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stock', type=Path, required=True, help='pinned original FFmpeg build directory')
    parser.add_argument('--candidate', type=Path, required=True, help='same FFmpeg build with --enable-libvive-transpose')
    parser.add_argument('--out', type=Path, required=True, help='fresh results directory for each measurement')
    parser.add_argument('--measure', action='store_true', help='run paired timings after the byte comparisons')
    parser.add_argument('--blocks', type=int, default=12, help='even paired block count per cell')
    parser.add_argument('--pixels-per-sample', type=int, default=4000000, help='target source pixels processed per interval')
    parser.add_argument('--seed', type=int, default=23908)
    parser.add_argument('--cpu', type=int, help='pin driver and children to one Linux CPU')
    parser.add_argument('--vive-revision', help='Git revision of the checked filter supplied by the builder')
    parser.add_argument('--compiler-revision', help='Git revision of nativeC and runtime supplied by the builder')
    a = parser.parse_args()
    if a.blocks < 4 or a.blocks % 2 or a.pixels_per_sample <= 0:
        parser.error('--blocks must be even and at least four; --pixels-per-sample must be positive')
    if a.cpu is not None:
        if not hasattr(os, 'sched_setaffinity'):
            parser.error('--cpu requires Linux scheduler affinity')
        os.sched_setaffinity(0, {a.cpu})
    a.out.mkdir(parents=True, exist_ok=True)
    builds = dict(stock=a.stock.resolve(), vive=a.candidate.resolve())
    versions = {arm: subprocess.check_output([build/'ffmpeg', '-version'], text=True).splitlines()[:3]
                for arm, build in builds.items()}
    for arm, banner in versions.items():
        if not banner[0].startswith('ffmpeg version 8.1.1 ') or ('--enable-libvive-transpose' in banner[2]) != (arm == 'vive'):
            raise ValueError(f'{arm}: expected FFmpeg 8.1.1 with the requested transpose configuration; got {banner}')
    treatment = configurations(versions)
    with TemporaryDirectory(prefix='vive-transpose-client-') as temp:
        tmp = Path(temp)
        exes = {arm: tmp / arm for arm in ARMS}
        links = {arm: compile_client(build, exes[arm]) for arm, build in builds.items()}
        admission = qualify(exes, tmp)
        print(f'{len(admission)} registered transpose cases matched stock, including {sum(x["visible_bytes"] for x in admission):,} output bytes per arm.', flush=True)
        (a.out/'qualification.json').write_text(json.dumps(admission, indent=2) + '\n')
        if not a.measure:
            return
        start = utc(); load_before = os.getloadavg()
        observations, cases = measure(exes, a)
        finish = utc(); load_after = os.getloadavg()
    # Preserve argv faithfully while removing local workspace/scratch prefixes.
    roots = [(str(tmp), '$CLIENTS'), (str(HERE.parents[2]), '$VIVE_ROOT')]
    roots = [(str(builds['stock']), '$STOCK_BUILD'), (str(builds['vive']), '$CANDIDATE_BUILD'), *roots]
    def portable(arg):
        for path, name in roots:
            arg = arg.replace(path, name)
        return arg
    processor = (subprocess.check_output(['sysctl','-n','machdep.cpu.brand_string'], text=True).strip()
                 if sys.platform == 'darwin' else platform.processor() or platform.machine())
    record = dict(ffmpeg_revision=FFMPEG_REVISION, vive_revision=a.vive_revision, compiler_revision=a.compiler_revision,
                  versions={arm:[portable(line) for line in data] for arm,data in versions.items()},
                  client_link_argv={arm: [portable(s) for s in cmd] for arm,cmd in links.items()},
                  platform=platform.platform(), processor=processor, logical_cpus=os.cpu_count(),
                  os_cpu_affinity=sorted(os.sched_getaffinity(0)) if hasattr(os, 'sched_getaffinity') else None,
                  graph_threads=1, start_utc=start, finish_utc=finish,
                  load_before=list(load_before), load_after=list(load_after), candidate_only_config=[portable(option) for option in treatment], seed=a.seed, blocks=a.blocks,
                  target_pixels_per_sample=a.pixels_per_sample, raw_rows=observations, cases=cases,
                  timed_work='CLOCK_MONOTONIC over alternating two preallocated input AVFrames. Each operation adds with KEEP_REF to buffer, pulls a frame from buffersink through registered transpose and unreferences the output. Input creation, graph setup and two full-frame oracle checks on both sides of an interval are outside the timer.')
    (a.out/'results.json').write_text(json.dumps(record, indent=2) + '\n')
    for row in cases:
        print(f'{row["format"]} {row["width"]}x{row["height"]} {row["direction"]}: {row["vive_over_stock"]:.3f}x stock; paired IQR {row["ratio_iqr"][0]:.3f}–{row["ratio_iqr"][1]:.3f}')


if __name__ == '__main__':
    main()
