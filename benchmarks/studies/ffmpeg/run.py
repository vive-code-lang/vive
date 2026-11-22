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
from threading import Thread
from time import perf_counter_ns

sys.path.insert(0,str(Path(__file__).resolve().parent))
from model import HERE, ROOT, PORT, cache_path
import sibling_ticks
sys.path[:0] = [str(PORT),str(ROOT)]
from benchmarks.process_memory import RssLauncher, rss_bytes


class Products:
    def __init__(self, cache, overrides, inputs, sources, requested_jobs=(), *, all_jobs=False):
        self.cache = cache
        self.overrides = overrides
        self.used = {}
        self.requested_jobs = set(requested_jobs)
        self.all_jobs = all_jobs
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
                for field in ('ffmpeg_revision','vive_revision','profile','port_base','core_revision','source_overrides','float_core_revision','checked_fixed_synthesis_import','checked_float_window_import'):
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
                for field in ('ffmpeg_revision','runtime_revision'):
                    if field in build:
                        metadata[field] = build[field]
                break
        for part in path.parts:
            if len(part)==40 and all(ch in '0123456789abcdef' for ch in part):
                metadata['release_revision'] = part
                break
        self.used[arm] = metadata
        return path


def write_pipe(stream, data):
    try:
        with stream:
            stream.write(data)
    except BrokenPipeError:
        # Some bounded decoders stop reading after their requested frame count.
        pass


def execute(command, output, stdin=None, sibling=None, *, process_group=False, stderr_timer=None):
    argv = [str(a) for a in command]

    def expired(signum, frame):
        raise TimeoutError(f'Command exceeded 90 seconds: {argv}')

    with output.open('wb') as out, tempfile.TemporaryFile() as err:
        previous = signal.signal(signal.SIGALRM, expired)
        signal.alarm(90)
        try:
            before = sibling_ticks.sample(sibling)
            start = perf_counter_ns()
            child = subprocess.Popen(argv, stdin=subprocess.PIPE if stdin is not None else None,
                                     stdout=out, stderr=err, start_new_session=process_group)
            writer = Thread(target=write_pipe,args=(child.stdin,stdin)) if stdin is not None else None
            if writer:
                writer.start()
            try:
                _,status,usage = os.wait4(child.pid,0)
            except TimeoutError:
                if process_group:
                    os.killpg(child.pid, signal.SIGKILL)
                else:
                    child.kill()
                _,status,_ = os.wait4(child.pid,0)
                child.returncode=os.waitstatus_to_exitcode(status)
                raise
            finally:
                if writer:
                    writer.join()
            elapsed = perf_counter_ns()-start
            after = sibling_ticks.sample(sibling)
            child.returncode=os.waitstatus_to_exitcode(status)
        finally:
            signal.alarm(0)
            signal.signal(signal.SIGALRM,previous)
        if child.returncode:
            err.seek(0)
            raise RuntimeError(f"{argv} exited {child.returncode}\n{err.read().decode(errors='replace')}")
        timer = {}
        if stderr_timer:
            err.seek(0)
            timer = stderr_timer(err.read())
    user_ns=round(usage.ru_utime*1e9)
    system_ns=round(usage.ru_stime*1e9)
    rss=rss_bytes(usage.ru_maxrss)
    return dict(wall_ns=elapsed,child_cpu_ns=user_ns+system_ns,user_ns=user_ns,system_ns=system_ns,
                max_rss_bytes=rss,stdout_bytes=output.stat().st_size,
                voluntary_switches=usage.ru_nvcsw,involuntary_switches=usage.ru_nivcsw,
                **timer, **sibling_ticks.delta(sibling,before,after))


def native_peak(launcher, command, output, stdin):
    execute(launcher.command(command), output, stdin, process_group=True)
    return launcher.peak_bytes()


def summarize(samples, reference, units, operation_units=None):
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
            result[arm]['operation_ns_per_unit']=median(sample['operation_ns']/(operation_units or units) for sample in group)
            result[arm]['paired_operation_ratio']=median(sample['operation_ns']/paired[sample['round']]['operation_ns'] for sample in group)
        if 'operation_cpu_ns' in group[0]:
            result[arm]['operation_cpu_ns_per_unit'] = median(
                sample['operation_cpu_ns']/(operation_units or units) for sample in group)
    return result


def main():
    from recipes import RECIPES
    # The historical port has an authoring namespace. Once the study modules
    # are loaded, leave later imports to the port's original module search path.
    sys.path[:] = [entry for entry in sys.path if entry!=str(HERE)]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('case', choices=RECIPES)
    parser.add_argument('--rounds', type=int, default=2)
    parser.add_argument('--warmups', type=int, default=0, help='untimed command repetitions before the paired rounds')
    parser.add_argument('--cache', type=Path, default=os.environ.get('VIVE_FFMPEG_CACHE'))
    parser.add_argument('--sources', type=Path, help='source snapshots created by prepare.py stage')
    selection = parser.add_mutually_exclusive_group()
    selection.add_argument('--all-jobs', action='store_true', help='run every bounded job in this study')
    selection.add_argument('--job', action='append', default=[], metavar='NAME',
                        help='run only the named workload within this profile (repeatable)')
    parser.add_argument('--arm', action='append', default=[], metavar='NAME=PATH',
                        help='use an explicitly prepared stock, checked or control executable')
    parser.add_argument('--input', action='append', default=[], metavar='NAME=PATH',
                        help='override a named external historical media fixture')
    parser.add_argument('--artifacts', type=Path, help='retain samples and inputs in a new directory')
    parser.add_argument('--cpu', type=int, help='pin the receiver and child commands to a Linux CPU')
    parser.add_argument('--rss-control', action='store_true', help='measure the qualification and timed commands from a small native launcher after the paired rounds')
    parser.add_argument('--cc', default=os.environ.get('CC', 'cc'), help='C compiler for the optional RSS launcher')
    args = parser.parse_args()
    if args.rounds < 1:
        parser.error('--rounds must be positive')
    if args.cpu is not None:
        os.sched_setaffinity(0,{args.cpu})
    sibling = sibling_ticks.sibling_of(args.cpu)
    args.cache = cache_path(args.cache)
    products = Products(args.cache, dict(arg.split('=',1) for arg in args.arm),
        {name:Path(path).resolve() for name,path in (value.split('=',1) for value in args.input)},args.sources,args.job,all_jobs=args.all_jobs)
    with tempfile.TemporaryDirectory(prefix='vive-ffmpeg-product-') as temp:
        folder = args.artifacts.resolve() if args.artifacts else Path(temp).resolve()
        if args.artifacts:
            folder.mkdir(parents=True)
        launcher = RssLauncher(temp, args.cc) if args.rss_control else None
        jobs,scope = RECIPES[args.case](products,folder)
        if args.job:
            missing = set(args.job) - {job.name for job in jobs}
            if missing:
                parser.error('unknown workload: ' + ', '.join(sorted(missing)))
            jobs = [job for job in jobs if job.name in args.job]
        records=[]
        for job in jobs:
            output = {}
            qualified = {}
            first_qualification = {}
            commands = {}
            inputs = {path:path.read_bytes() for path in set((job.stdin_files or {}).values())}
            stdin = {arm:inputs[path] for arm,path in (job.stdin_files or {}).items()}
            for arm, command in job.commands.items():
                output[arm] = folder/f'{job.name}-{arm}.out'
                qualified[arm] = (folder/f'{job.name}-{arm}.qualified'
                                  if job.qualification or job.discard_timed_stdout else output[arm])
                commands[arm] = command
                first_qualification[arm] = execute((job.qualification or commands)[arm],qualified[arm],stdin.get(arm),sibling)
            observed = job.output_files or qualified
            qualified_bytes = {arm: path.stat().st_size for arm, path in observed.items()}
            reference = job.observe(observed['stock'] if 'stock' in observed else next(iter(observed.values())))
            for arm in commands:
                if job.observe(observed[arm]) != reference:
                    raise RuntimeError(f'{job.name}: {arm} output differs from the stock observation')
            for _ in range(args.warmups):
                for arm, command in commands.items():
                    execute(command, Path(os.devnull) if job.discard_timed_stdout else output[arm],stdin.get(arm),sibling)
            samples=[]
            for round_id in range(args.rounds):
                order = list(commands)
                if len(order) > 2:
                    shift = round_id % len(order)
                    order = order[shift:] + order[:shift]
                    if round_id//len(order)%2:
                        order.reverse()
                elif round_id%2:
                    order.reverse()
                for arm in order:
                    sample = execute(commands[arm], Path(os.devnull) if job.discard_timed_stdout else output[arm],
                                     stdin.get(arm), sibling, stderr_timer=job.stderr_timer)
                    if job.output_files:
                        sample['output_file_bytes'] = job.output_files[arm].stat().st_size
                    if job.inner_timer:
                        sample.update(job.inner_timer(output[arm]))
                    samples.append(dict(arm=arm,round=round_id,**sample))
            baseline='stock' if 'stock' in commands else next(iter(commands))
            records.append(dict(name=job.name, units=job.units,unit=job.unit, samples=samples,
                reference=baseline, qualification_bytes=qualified_bytes, first_qualification=first_qualification, medians=summarize(samples,baseline,job.units,job.operation_units),
                commands={arm:[str(a).replace(str(folder),'$RUN') for a in cmd] for arm,cmd in commands.items()}))
            if launcher:
                peaks = {}
                for arm, command in commands.items():
                    grade = (job.qualification or commands)[arm]
                    grade_peak = native_peak(launcher, grade, qualified[arm], stdin.get(arm))
                    if job.observe(observed[arm]) != reference:
                        raise RuntimeError(f'{job.name}: {arm} RSS control output differs from the qualified observation')
                    timed_peak = grade_peak
                    if grade != command or job.discard_timed_stdout:
                        destination = Path(os.devnull) if job.discard_timed_stdout else output[arm]
                        timed_peak = native_peak(launcher, command, destination, stdin.get(arm))
                    peaks[arm] = {'qualification': grade_peak, 'timed_command': timed_peak}
                records[-1]['native_peak_rss_bytes'] = peaks
            if job.operation_units:
                records[-1]['operation_units']=job.operation_units
            if job.stdin_files:
                records[-1]['stdin_files']={arm:str(path).replace(str(folder),'$RUN') for arm,path in job.stdin_files.items()}
                records[-1]['stdin_bytes']={arm:len(data) for arm,data in stdin.items()}
        report = dict(case=args.case, scope=scope, machine=platform.machine(), system=platform.system(),
            suite_revision=((ROOT/'revision').read_text().strip() if (ROOT/'revision').is_file() else
                            subprocess.check_output(['git','-C',ROOT,'rev-parse','HEAD'],text=True).strip()),
            products=products.used, cpu=args.cpu, warmups=args.warmups, jobs=records,
            rss_observer='Python-launched child wait4. Small Linux children can inherit the launcher memory high-water mark.')
        if args.artifacts:
            (folder/'report.json').write_text(json.dumps(report,indent=2)+'\n')
        print(json.dumps(report,indent=2))


if __name__ == '__main__':
    main()
