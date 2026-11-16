"""Fresh-CLI wall time as one Surface module or its import graph grows."""
import argparse
import json
import random
import statistics
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from measure import cpu, save, timed


def programs(directory):
    directory.mkdir()
    jobs = {}
    for count in (8, 32, 128):
        path = directory/f'unit-{count}.vive'
        path.write_text('module policy; domain W = 0..255;\n'
            + ''.join(f'within{i}(a:W,b:W)->Bool {{ return a < b; }}\n' for i in range(count))
            + 'pub decision(a:W,b:W)->Bool { return within0(a,b); }\n')
        jobs[f'procedures-{count}'] = path
    for count in (2, 8, 24):
        graph = directory/f'graph-{count}'
        graph.mkdir()
        for i in range(count):
            (graph/f'leaf{i}.vive').write_text(f'module leaf{i}; pub test(a:Bool,b:Bool)->Bool {{ return a && b; }}\n')
        root = graph/'entry.vive'
        root.write_text('module dispatch;\n' + ''.join(f'import leaf{i};\n' for i in range(count))
                       + 'pub decision(a:Bool,b:Bool)->Bool { return leaf0.test(a,b); }\n')
        jobs[f'imports-{count}'] = root
    return jobs


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--checkout',required=True,type=Path)
    p.add_argument('--revision',required=True)
    p.add_argument('--output',required=True,type=Path)
    p.add_argument('--rounds',type=int,default=9)
    args = p.parse_args()
    frontend = args.checkout.resolve()/'surface/vive'
    out = args.output.resolve()
    out.mkdir(parents=True,exist_ok=True)
    workloads = programs(out/'programs')
    clocks = {name:[] for name in workloads}
    stages = {name:{} for name in workloads}
    sys.path.insert(0,str(args.checkout.resolve()))
    rng = random.Random(195)
    for trial in range(1+args.rounds):
        names = list(workloads)
        rng.shuffle(names)
        for name in names:
            ns, _ = timed([frontend,'check',workloads[name]])
            if trial:
                clocks[name].append(ns)
    # The pre-cutover API exists only in a deliberately supplied historical checkout.
    # Loading it here reproduces the old in-process measurements without retaining its code.
    if not (args.checkout/'core/.lake/build/bin/surfaceCompiler').is_file():
        from surface.compiler.modules import load
        from time import perf_counter_ns
        for name,path in workloads.items():
            samples = []
            for trial in range(1+args.rounds):
                start = perf_counter_ns()
                load(path)
                ns = perf_counter_ns()-start
                if trial:
                    samples.append(ns)
            stages[name]['loadCheckNs'] = samples
    else:
        from surface.tools.native_frontend import request
        for name,path in workloads.items():
            result = request('measure',path=str(path),entry='decision',calls='inline',rounds=1+args.rounds)
            stages[name] = {key:result[key][1:] for key in ('parseNs','loadCheckNs','lowerNs')}
    save(out/'scaling.json',dict(cpu=cpu(), revision=args.revision, wall_ns=clocks, stages=stages))
    print(json.dumps({k:dict(command_ms=round(statistics.median(t)/1e6,3),
                             check_ms=round(statistics.median(stages[k]['loadCheckNs'])/1e6,3))
                      for k,t in clocks.items()}))



if __name__ == '__main__':
    main()
