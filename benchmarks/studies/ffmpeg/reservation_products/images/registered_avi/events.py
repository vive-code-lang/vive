"""Measure each original pipe-captured child and validate its complete movie or packet stream."""
import argparse
import json
from pathlib import Path
import re
import resource
from statistics import mean
import subprocess
import time


def arguments(values=None):
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('kind',choices=('program','cljr-resident','avi-resident'))
    p.add_argument('expected',type=Path)
    p.add_argument('saved',type=Path)
    p.add_argument('children',type=int)
    p.add_argument('frames',type=int)
    p.add_argument('input')
    p.add_argument('history')
    p.add_argument('command',nargs=argparse.REMAINDER)
    return p.parse_args(values)


def measure(args,retain_output=True):
    expected = args.expected.read_bytes()
    feed = Path(args.input).read_bytes() if args.input!='-' else None
    samples = []
    for _ in range(args.children):
        before = resource.getrusage(resource.RUSAGE_CHILDREN)
        start = time.monotonic_ns()
        child = subprocess.Popen(args.command,stdin=subprocess.PIPE if feed is not None else subprocess.DEVNULL,
                                 stdout=subprocess.PIPE,stderr=subprocess.PIPE)
        raw,diagnostics = child.communicate(feed)
        wall = time.monotonic_ns()-start
        after = resource.getrusage(resource.RUSAGE_CHILDREN)
        if child.returncode:
            raise RuntimeError(f'{args.command[0]} exited {child.returncode}: {diagnostics[-300:]!r}')
        sample = dict(wall_ns=wall,user_ns=round((after.ru_utime-before.ru_utime)*1e9),
                      system_ns=round((after.ru_stime-before.ru_stime)*1e9),output_bytes=len(raw),stderr_bytes=len(diagnostics),
                      minor_faults=after.ru_minflt-before.ru_minflt,major_faults=after.ru_majflt-before.ru_majflt,
                      voluntary_switches=after.ru_nvcsw-before.ru_nvcsw,involuntary_switches=after.ru_nivcsw-before.ru_nivcsw)
        if args.kind=='avi-resident':
            history = json.loads(raw)
            required = json.loads(Path(args.history).read_text())
            observed = {k:history[k] for k in required}
            if observed!=required:
                raise ValueError('the native resident changed its packet, frame or pixel history')
            sample['operation_ns'] = history['elapsed_ns']
            checked = (json.dumps(observed,sort_keys=True)+'\n').encode()
        else:
            if raw!=expected:
                raise ValueError('the native child changed the independent full movie or encoded packet stream')
            checked = raw
            sample['operation_ns'] = wall
            if args.kind=='cljr-resident':
                match = re.fullmatch(rb'resident_ns=(\d+) frames=(\d+)\n',diagnostics)
                if not match or int(match[2])!=args.frames:
                    raise ValueError('the CLJR resident did not report the complete registered frame count')
                sample['operation_ns'] = int(match[1])
        samples.append(sample)
    if retain_output:
        args.saved.write_bytes(checked)
    return dict(operation_ns=round(mean(x['operation_ns'] for x in samples)),children=len(samples),
                frames_per_child=args.frames,verified_output_bytes_per_child=len(expected),child_samples=samples)


if __name__=='__main__':
    print(json.dumps(measure(arguments())))
