"""Compare registered stock, original Vive, and selected Vive PNG decoders in balanced triples."""
import argparse
from itertools import permutations
import json
import os
from pathlib import Path
import platform
import random
import statistics
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from png_timing import BLOCKS, SEED, capture, corpus, harness, table
from reference import RELEASE, REVISION

ORIGINAL = '9126ce2526687322dfa884fd8fd7c835d8ee3904'


def observations(exes, cases, out):
    rng = random.Random(SEED)
    order = list(cases)
    schedule = {}
    for case in order:
        choices = list(permutations(exes))*2
        rng.shuffle(choices)
        schedule[case] = choices
    samples = []
    for block in range(BLOCKS):
        rng.shuffle(order)
        for case in order:
            name, w, h, layout = case
            raw, packet, reps, _ = cases[case]
            for pos, mode in enumerate(schedule[case][block],1):
                elapsed = int(capture([exes[mode], w, h, raw, packet, reps]))
                samples.append(dict(block=block+1, position=pos, content=name, width=w, height=h,
                                    layout=layout, implementation=mode, frames=reps,
                                    packet_bytes=packet.stat().st_size, elapsed_ns=elapsed))
        table(out/'timings.tsv', samples)
        print(f'block {block+1}/{BLOCKS}', flush=True)
    return samples


def summarize(samples, cases, modes):
    summary = []
    for case in cases:
        content, w, h, layout = case
        subset = [r for r in samples if (r['content'],r['width'],r['height'],r['layout']) == case]
        obs = [{r['implementation']:r['elapsed_ns']/r['frames'] for r in subset if r['block'] == b}
               for b in range(1, BLOCKS+1)]
        result = dict(content=content, width=w, height=h, layout=layout)
        for mode in modes:
            result[mode+'_ms'] = round(statistics.median(o[mode] for o in obs)/1e6, 4)
        for left,right in [('original','stock'),('candidate','stock'),('candidate','original')]:
            ratios = sorted(o[left]/o[right] for o in obs)
            name = left+'_over_'+right
            result[name] = round(statistics.median(ratios), 4)
            result[name+'_orderstat_3'] = round(ratios[2], 4)
            result[name+'_orderstat_10'] = round(ratios[9], 4)
        summary.append(result)
    return summary


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--stock', type=Path, required=True)
    p.add_argument('--original', type=Path, required=True, help='Checked build of the original worker at ' + ORIGINAL)
    p.add_argument('--candidate', type=Path, required=True)
    p.add_argument('--work', type=Path, required=True)
    p.add_argument('--out', type=Path, required=True)
    p.add_argument('--condition', required=True, help='Record the host conditions during sampling')
    p.add_argument('--preflight', action='store_true', help='Compile and check all pixels, without collecting timing')
    a = p.parse_args()
    work, out = a.work.resolve(), a.out.resolve()
    work.mkdir(parents=True, exist_ok=True)
    out.mkdir(parents=True, exist_ok=True)
    builds = {k:getattr(a,k).resolve() for k in ('stock','original','candidate')}
    exes = {name:harness(build,work,name) for name,build in builds.items()}
    cases = corpus(builds['stock'],work)
    for (_, w, h, _), (raw, packet, _, _) in cases.items():
        for exe in exes.values():
            capture([exe,w,h,raw,packet,1])
    if a.preflight:
        print(f'{len(cases)} preflights passed for each of {len(builds)} registered decoders.')
        return
    load = os.getloadavg()
    samples = observations(exes,cases,out)
    table(out/'summary.tsv',summarize(samples,cases,builds))
    system = platform.system()
    cpu = (capture(['sysctl','-n','machdep.cpu.brand_string'],text=True).strip() if system=='Darwin' else
           next((s.partition(':')[2].strip() for s in Path('/proc/cpuinfo').read_text().splitlines()
                 if s.startswith('model name')), platform.machine()))
    meta = dict(system=system, machine=platform.machine(), cpu=cpu,
                compiler=capture(['cc','--version'],text=True).splitlines()[0],
                ffmpeg_release=RELEASE, ffmpeg_revision=REVISION, frozen_png_revision=ORIGINAL,
                condition=a.condition, affinity=sorted(os.sched_getaffinity(0)) if hasattr(os,'sched_getaffinity') else 'unrestricted',
                loadavg_start=load, loadavg_end=os.getloadavg(), blocks=BLOCKS, seed=SEED, codec_threads=1, warmups=3,
                schedule='Each of six permutations occurs twice per case, with randomized case order per block.',
                timed='AVCodec submission, receipt and release; all bytes checked before warmup; identical packets for all builds.',
                cases=[dict(content=k[0],width=k[1],height=k[2],layout=k[3],frames=v[2],
                            filters=[v[3].count(i) for i in range(5)],packet_bytes=v[1].stat().st_size)
                       for k,v in cases.items()])
    (out/'metadata.json').write_text(json.dumps(meta,indent=2)+'\n')


if __name__ == '__main__':
    main()
