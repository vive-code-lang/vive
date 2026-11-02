"""Time complete packed and planar aloop commands after comparing their actual output bytes."""
import argparse
import json
import os
from pathlib import Path
import resource
import statistics
import struct
import subprocess
import sys
import time

from run import cpu_ticks, utc, write_rows

FRAMES = 262147
LOOP_FRAMES = 131071
REPEATS = 12
MODES = ('packed', 'planar')


def arguments(binary, inputfile, mode, output):
    planar = mode == 'planar'
    filters = (['aformat=sample_fmts=fltp'] if planar else [])
    filters += [f'asetnsamples=n={1024 if planar else 97}:p=0',
                f'aloop=loop={REPEATS}:size={LOOP_FRAMES}:start=0']
    return [binary, '-nostdin', '-v', 'error', '-y', '-threads', '1', '-filter_threads', '1',
            '-f', 's16le', '-ar', '48000', '-ac', '2', '-i', inputfile, '-af', ','.join(filters),
            '-threads', '1', '-c:a', 'pcm_f32le' if planar else 'pcm_s16le',
            '-f', 'f32le' if planar else 's16le', *output]


def output_oracles(inputfile):
    pcm = b''.join(struct.pack('<h', ((i*1537+(i%2)*719+497) % 65536)-32768) for i in range(FRAMES*2))
    inputfile.write_bytes(pcm)
    packed = pcm[:4*LOOP_FRAMES] * REPEATS + pcm
    float_input = b''.join(struct.pack('<f', x/32768) for x, in struct.iter_unpack('<h', pcm))
    return {'packed': packed, 'planar': float_input[:8*LOOP_FRAMES] * REPEATS + float_input}


def measured(program, source, mode, cpu, expected, pair, order):
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    utc0 = time.time_ns()
    start = time.clock_gettime_ns(time.CLOCK_MONOTONIC_RAW)
    proc = subprocess.Popen(arguments(program, source, mode, ['-progress', 'pipe:1', '/dev/null']),
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    affinity = os.sched_getaffinity(proc.pid)
    stdout, stderr = proc.communicate(timeout=60)
    wall = time.clock_gettime_ns(time.CLOCK_MONOTONIC_RAW) - start
    utc1 = time.time_ns()
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    if proc.returncode or stderr or affinity != {cpu}:
        raise ValueError((proc.returncode, stderr, affinity))
    progress = dict(row.split('=', 1) for row in stdout.decode().splitlines())
    if progress['progress'] != 'end' or int(progress['total_size']) != expected:
        raise ValueError(progress)
    return dict(mode=mode, pair=pair, order=order, pid=proc.pid, cpu=cpu, utc_begin_ns=utc0,
                utc_end_ns=utc1, wall_ns=wall, user_us=round((after.ru_utime-before.ru_utime)*1e6),
                system_us=round((after.ru_stime-before.ru_stime)*1e6),
                voluntary_switches=after.ru_nvcsw-before.ru_nvcsw, involuntary_switches=after.ru_nivcsw-before.ru_nivcsw,
                output_bytes=int(progress['total_size']), output_us=int(progress['out_time_us']))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--arm', action='append', nargs=2, metavar=('NAME','FFMPEG'), required=True)
    parser.add_argument('--cpu', type=int, required=True)
    parser.add_argument('--sibling', type=int, required=True)
    parser.add_argument('--work', type=Path, required=True)
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    arms = dict(args.arm)
    if len(arms) != 3 or list(arms)[0] != 'stock':
        parser.error('supply stock, released scalar and map arms')
    args.work.mkdir(parents=True,exist_ok=True)
    source = args.work/'stereo.s16le'
    os.sched_setaffinity(0, {args.cpu})
    oracles = output_oracles(source)
    metadata = {}
    for mode in MODES:
        for binary in arms.values():
            out = subprocess.run(arguments(binary,source,mode,['pipe:1']),capture_output=True,check=True)
            if out.stdout != oracles[mode] or out.stderr:
                raise ValueError((binary, mode, len(out.stdout), out.stderr))
        metadata[mode] = dict(output_bytes=len(oracles[mode]),
                              argv=[str(x) for x in arguments('ffmpeg',source,mode,['-progress','pipe:1','/dev/null'])])
    # Every measured invocation opens the same cache-resident input, encodes
    # the full output and reports its actual byte count to the parent.
    start, ticks, load = utc(), cpu_ticks((args.cpu,args.sibling)), os.getloadavg()
    rows = []
    for pair in range(12):
        for i in range(len(MODES)):
            mode = MODES[(i+pair) % len(MODES)]
            for j in range(len(arms)):
                arm = list(arms)[(pair + i + j * (-1 if pair%2 else 1)) % len(arms)]
                row = measured(arms[arm],source,mode,args.cpu,len(oracles[mode]),pair,j)
                rows.append(dict(sequence=len(rows)+1,arm=arm,**row))
    summary = {}
    for mode in MODES:
        selected = [r for r in rows if r['mode']==mode]
        assert len({(r['output_bytes'],r['output_us']) for r in selected}) == 1
        groups = [{r['arm']:r['wall_ns'] for r in selected if r['pair']==i} for i in range(12)]
        elapsed = {arm:statistics.median(g[arm] for g in groups)/1e6 for arm in arms}
        ratios = {}
        for i, a in enumerate(arms):
            for b in list(arms)[:i]:
                ratio = [g[a]/g[b] for g in groups]
                lo, _, hi = statistics.quantiles(ratio,n=4,method='inclusive')
                ratios[f'{a}/{b}'] = dict(median=statistics.median(ratio),iqr=[lo,hi])
        summary[mode] = dict(median_ms=elapsed,paired=ratios)
    report = dict(utc_start=start,utc_end=utc(),cpu=args.cpu,sibling=args.sibling,ticks_before=ticks,
                  ticks_after=cpu_ticks((args.cpu,args.sibling)),load_before=load,load_after=os.getloadavg(),
                  arms=arms,input_frames=FRAMES,loop_frames=LOOP_FRAMES,repeats=REPEATS,
                  children=len(rows),modes=metadata,summary=summary)
    args.out.mkdir(parents=True,exist_ok=True)
    (args.out/'result.json').write_text(json.dumps(report,indent=2)+'\n')
    write_rows(args.out/'samples.tsv',rows)


if __name__ == '__main__':
    main()
