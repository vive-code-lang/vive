#!/usr/bin/env python3
"""Measure a real, short FFmpeg command with matched products and observable output."""
import argparse
import json
import os
from pathlib import Path
import platform
import signal
from statistics import median
import subprocess
import sys
import tempfile
from time import perf_counter_ns

sys.path.insert(0,str(Path(__file__).resolve().parent))
from model import HERE, ROOT, PORT
sys.path[:0] = [str(PORT),str(ROOT)]


class Products:
    def __init__(self, cache, overrides, inputs, sources):
        self.cache = cache
        self.overrides = overrides
        self.used = {}
        self.inputs = inputs
        self.sources = sources or cache/'historical/sources'

    def exe(self, arm, relative):
        path = Path(self.overrides.get(arm, self.cache/relative)).resolve()
        if not path.is_file():
            raise SystemExit(f'{arm} product is missing at {path}. Supply --arm {arm}=/absolute/path/to/the/matched/product')
        metadata = {'path':str(path),'executable_bytes':path.stat().st_size}
        for directory in path.parents:
            receipt = directory/'registered.json'
            if receipt.is_file():
                build = json.loads(receipt.read_text())
                for field in ('ffmpeg_revision','vive_revision','profile'):
                    if field in build:
                        metadata[field] = build[field]
                metadata['build_receipt'] = str(receipt)
                break
        for directory in path.parents:
            member=path.relative_to(directory).parts[0]
            name=member if member in ('stock','vive') else 'pair'
            receipt=directory/(name+'-build.json')
            if receipt.is_file():
                build=json.loads(receipt.read_text())
                metadata.update(port_revision=build['revision'],core_revision=build.get('core_revision'),
                                build_receipt=str(receipt))
                break
        for part in path.parts:
            if len(part)==40 and all(ch in '0123456789abcdef' for ch in part):
                metadata['release_revision'] = part
                break
        self.used[arm] = metadata
        return path


def execute(command, output):
    argv = [str(a) for a in command]

    def expired(signum, frame):
        raise TimeoutError(f'Command exceeded 90 seconds: {argv}')

    with output.open('wb') as out, tempfile.TemporaryFile() as err:
        previous = signal.signal(signal.SIGALRM, expired)
        signal.alarm(90)
        try:
            start = perf_counter_ns()
            child = subprocess.Popen(argv, stdout=out, stderr=err)
            try:
                _,status,usage = os.wait4(child.pid,0)
            except TimeoutError:
                child.kill()
                _,status,_ = os.wait4(child.pid,0)
                child.returncode=os.waitstatus_to_exitcode(status)
                raise
            elapsed = perf_counter_ns()-start
            child.returncode=os.waitstatus_to_exitcode(status)
        finally:
            signal.alarm(0)
            signal.signal(signal.SIGALRM,previous)
        if child.returncode:
            err.seek(0)
            raise RuntimeError(f"{argv} exited {child.returncode}\n{err.read().decode(errors='replace')}")
    user_ns=round(usage.ru_utime*1e9)
    system_ns=round(usage.ru_stime*1e9)
    rss=usage.ru_maxrss*(1 if sys.platform=='darwin' else 1024)
    return dict(wall_ns=elapsed,child_cpu_ns=user_ns+system_ns,user_ns=user_ns,system_ns=system_ns,
                max_rss_bytes=rss,stdout_bytes=output.stat().st_size)


def summarize(samples, reference, units):
    paired={sample['round']:sample for sample in samples if sample['arm']==reference}
    result={}
    for arm in dict.fromkeys(sample['arm'] for sample in samples):
        group=[sample for sample in samples if sample['arm']==arm]
        result[arm]={
            'wall_ns_per_unit':median(sample['wall_ns']/units for sample in group),
            'child_cpu_ns_per_unit':median(sample['child_cpu_ns']/units for sample in group),
            'paired_wall_ratio':median(sample['wall_ns']/paired[sample['round']]['wall_ns'] for sample in group),
            'max_rss_bytes':median(sample['max_rss_bytes'] for sample in group),
        }
        if 'operation_ns' in group[0]:
            result[arm]['operation_ns_per_unit']=median(sample['operation_ns']/units for sample in group)
    return result


def main():
    from recipes import RECIPES
    # The historical port has an authoring namespace. Once the study modules
    # are loaded, leave later imports to the port's original module search path.
    sys.path[:] = [entry for entry in sys.path if entry!=str(HERE)]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('case', choices=RECIPES)
    parser.add_argument('--rounds', type=int, default=2)
    parser.add_argument('--cache', type=Path, default=os.environ.get('VIVE_FFMPEG_CACHE'))
    parser.add_argument('--sources', type=Path, help='source snapshots created by prepare.py stage')
    parser.add_argument('--arm', action='append', default=[], metavar='NAME=PATH',
                        help='use an explicitly prepared stock, checked or control executable')
    parser.add_argument('--input', action='append', default=[], metavar='NAME=PATH',
                        help='override a named external historical media fixture')
    parser.add_argument('--artifacts', type=Path, help='retain samples and inputs in a new directory')
    parser.add_argument('--cpu', type=int, help='pin the receiver and child commands to a Linux CPU')
    args = parser.parse_args()
    if args.rounds < 1:
        parser.error('--rounds must be positive')
    if args.cpu is not None:
        os.sched_setaffinity(0,{args.cpu})
    if args.cache is None:
        common=Path(subprocess.check_output(['git','-C',ROOT,'rev-parse','--path-format=absolute','--git-common-dir'],text=True).strip())
        args.cache=common.parent/'.research-cache/ffmpeg'
    products = Products(args.cache, dict(arg.split('=',1) for arg in args.arm),
        {name:Path(path).resolve() for name,path in (value.split('=',1) for value in args.input)},args.sources)
    with tempfile.TemporaryDirectory(prefix='vive-ffmpeg-product-') as temp:
        folder = args.artifacts.resolve() if args.artifacts else Path(temp).resolve()
        if args.artifacts:
            folder.mkdir(parents=True)
        jobs,scope = RECIPES[args.case](products,folder)
        records=[]
        for job in jobs:
            output = {}
            commands = {}
            for arm, command in job.commands.items():
                output[arm] = folder/f'{job.name}-{arm}.out'
                commands[arm] = command
                execute((job.qualification or commands)[arm],output[arm])
            observed = job.output_files or output
            reference = job.observe(observed['stock'] if 'stock' in observed else next(iter(observed.values())))
            for arm in commands:
                if job.observe(observed[arm]) != reference:
                    raise RuntimeError(f'{job.name}: {arm} output differs from the stock observation')
            samples=[]
            for round_id in range(args.rounds):
                order = list(commands)
                if round_id%2: order.reverse()
                for arm in order:
                    sample = execute(commands[arm],output[arm])
                    if job.output_files:
                        sample['output_file_bytes'] = job.output_files[arm].stat().st_size
                    if job.inner_timer:
                        sample.update(job.inner_timer(output[arm]))
                    samples.append(dict(arm=arm,round=round_id,**sample))
            baseline='stock' if 'stock' in commands else next(iter(commands))
            records.append(dict(name=job.name, units=job.units,unit=job.unit, samples=samples,
                reference=baseline, medians=summarize(samples,baseline,job.units),
                commands={arm:[str(a).replace(str(folder),'$RUN') for a in cmd] for arm,cmd in commands.items()}))
        report = dict(case=args.case, scope=scope, machine=platform.machine(), system=platform.system(),
            suite_revision=((ROOT/'revision').read_text().strip() if (ROOT/'revision').is_file() else
                            subprocess.check_output(['git','-C',ROOT,'rev-parse','HEAD'],text=True).strip()),
            products=products.used, cpu=args.cpu, jobs=records)
        if args.artifacts:
            (folder/'report.json').write_text(json.dumps(report,indent=2)+'\n')
        print(json.dumps(report,indent=2))


if __name__ == '__main__':
    main()
