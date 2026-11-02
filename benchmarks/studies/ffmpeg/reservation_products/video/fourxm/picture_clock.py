#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Clock the one-picture interval from the original registered classic 4XM observer."""
import argparse
import filecmp
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parents[2]), str(HERE.parents[2]/'video')]
from host import host
from reservation_products import studies
from reservation_products.video.build import call, link, recipe
from reservation_products.video.fourxm.driver import film
from reservation_products.video.fourxm.observe import balanced, child
from run import Products

ARMS = ('stock','rgb','row','before','after')
HELD = ('first-after.raw','current-after.raw','packet-after.bin')


def clients(cache, out, cc):
    sdk = cache/'historical/video-fourxm-base/build'
    obj = out/'picture_clock.o'
    call([cc, '-O3', '-I'+str(sdk/'src'), '-I'+str(sdk), '-I'+str(HERE), '-c',
          HERE/'picture_clock.c', '-o', obj])
    linker = recipe(sdk, 'ffmpeg_g', 'libavcodec/libavcodec.a')
    products = studies()['fourxm'].output(cache)
    programs = {}
    for arm in ARMS:
        product = products/arm
        libraries = [] if arm=='stock' else json.loads((product/'providers/libraries.json').read_text())
        programs[arm] = out/('picture-'+arm)
        link(sdk, linker, [product/'4xm.o'], libraries, programs[arm], obj)
    return programs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cache', type=Path, default=HERE.parents[5]/'.research-cache/ffmpeg')
    parser.add_argument('--input', action='append', default=[], metavar='FILM=PATH')
    parser.add_argument('--film', choices=('version1','dracula','version2'), action='append')
    parser.add_argument('--cpu', type=int, required=True)
    parser.add_argument('--rounds', type=int, default=len(ARMS))
    parser.add_argument('--seed', type=int, action='append')
    parser.add_argument('--cc', default='clang-18')
    parser.add_argument('--artifacts', type=Path, required=True)
    args = parser.parse_args()
    out = args.artifacts.resolve()
    out.mkdir(parents=True, exist_ok=True)
    cache = args.cache.resolve()
    programs = clients(cache, out, args.cc)
    study = studies()['fourxm']
    overrides = {k: Path(v).resolve() for k,v in (arg.split('=',1) for arg in args.input)}
    products = Products(cache, {}, overrides, None)
    metadata = host(args.cpu, args.cc)
    os.sched_setaffinity(0, {args.cpu})
    result = {}
    for name in args.film or ['version1','dracula','version2']:
        movie = film(study, products, name)
        for mode in (('colour',) if name=='version2' else ('colour','gray')):
            reference = out/'reference'/name/mode
            scratch = out/'last-child'/name/mode
            reference.mkdir(parents=True, exist_ok=True)
            scratch.mkdir(parents=True, exist_ok=True)
            signature = subprocess.check_output([study.output(cache)/'stock/classic', movie, mode], cwd=reference)
            def sample(arm):
                output, usage = child([programs[arm], movie, mode], None, scratch)
                header, frame = output.split(b'\n',1)
                tag, wall, cpu = header.split()
                if tag!=b'PICTURE_CLOCK' or frame!=signature or any(
                        not filecmp.cmp(reference/f, scratch/f, shallow=False) for f in HELD):
                    raise ValueError(f'{arm}/{name}/{mode} changed the marked picture, prior frame or packet')
                usage.update(operation_ns=int(wall), operation_cpu_ns=int(cpu), frames=1)
                return usage
            result[name+'/'+mode] = balanced(ARMS, args.seed or [17], args.rounds, metadata['siblings'], sample)
            result[name+'/'+mode]['held_bytes'] = {f:(reference/f).stat().st_size for f in HELD}
    report = {'host':metadata, 'source':'original classic.c interval with native clocks', 'arms':ARMS, 'cases':result}
    (out/'report.json').write_text(json.dumps(report,indent=2)+'\n')
    print(len(result), 'registered warmed I-picture clock cells')


if __name__ == '__main__':
    main()
