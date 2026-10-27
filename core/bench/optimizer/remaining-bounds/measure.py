"""Build or time the real PNG copy helper and the complete checked row export."""
from pathlib import Path
import argparse, csv, itertools, json, os, platform, random, subprocess, sys, time

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / 'literal-bytes/timing'))
import measure
from check import make_probe
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('phase', choices=('build', 'qualify', 'time'))
parser.add_argument('cc', choices=('clang-18', 'gcc-13'))
parser.add_argument('suite', choices=('copy', 'row'))
parser.add_argument('--parent-core', type=Path, required=True)
parser.add_argument('--candidate-core', type=Path, required=True)
parser.add_argument('--png', type=Path, required=True, help='FFmpeg port png_encode.vive')
parser.add_argument('--out', type=Path, required=True)
parser.add_argument('--cpu', type=int)
args = parser.parse_args()
parent,candidate = args.parent_core.resolve(),args.candidate_core.resolve()
out = args.out.resolve() / args.suite / args.cc
out.mkdir(parents=True, exist_ok=True)
is_copy = args.suite == 'copy'
arms = ('parent', 'candidate', 'rust', 'cpp') if is_copy else ('parent', 'candidate')
name = 'copy_row_bench' if is_copy else 'png_encode_row'
source = make_probe(args.png.resolve(), out) if is_copy and args.phase == 'build' else args.png.resolve()
file = source.name
export = ((name, file, 'pngcopy', 6),)
modes = ('short', 'wide', 'truncated', 'mixed') if is_copy else ('gray', 'rgb', 'adam7', 'refused')
calls = (1<<19, 1<<15, 1<<17, 1<<16) if is_copy else (1<<16, 1<<11, 1<<17, 1<<19)
cpu = args.cpu
record = (out / (args.phase + '-children.jsonl')).open('x', buffering=1)

def launch(*argv):
    cmd = list(map(str, argv))
    start, utc = time.monotonic_ns(), time.time_ns()
    p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    mask = sorted(os.sched_getaffinity(p.pid))
    stdout, stderr = p.communicate()
    end, later = time.monotonic_ns(), time.time_ns()
    row = dict(pid=p.pid, argv=cmd, mask=mask, exit=p.returncode, utc=[utc,later],
               mono=[start,end], stderr=stderr.decode(), stdout_bytes=len(stdout))
    if len(stdout) < 512: row['stdout'] = stdout.decode()
    print(json.dumps(row, separators=(',', ':')), file=record)
    if p.returncode or (args.phase == 'time' and mask != [cpu]): raise RuntimeError(row)
    return stdout.decode()

measure.ARMS = arms
measure.run = launch
if args.phase == 'build':
    cfg = argparse.Namespace(out=out, parent_core=parent, candidate_core=candidate,
                             ports=source.parent, cc=args.cc, rustc='rustc',
                             cxx='clang++-18' if args.cc == 'clang-18' else 'g++-13')
    measure.build(cfg, export, here, here / ('clock.c' if is_copy else 'row_clock.c'))
    versions = {k: launch(v,'--version').splitlines()[0] for k,v in [('cc',cfg.cc),('cxx',cfg.cxx),('rust',cfg.rustc)]}
    (out/'build-info.json').write_text(json.dumps(dict(platform=platform.platform(),versions=versions,
        parent=str(parent), candidate=str(candidate), source=str(args.png.resolve()), modes=modes, calls=calls, seed=measure.SEED,
        flags=['-O3','-march=x86-64-v3','-ffunction-sections']),indent=2)+'\n')
    sys.exit(0)

cells = [(mode,pad) for mode in range(len(modes)) for pad in measure.PADS]

def invoke(arm, cell, n):
    mode,pad = cell
    ns,digest = launch(out/f'{arm}-{name}-{pad}',mode,n).split()
    return int(ns), int(digest)

if args.phase == 'time':
    if cpu is None: parser.error('--cpu is required for timing')
    os.sched_setaffinity(0, {cpu})
for cell in cells:
    digests = [invoke(a,cell,256)[1] for a in arms]
    if len(set(digests)) != 1: raise ValueError((cell,digests))
if args.phase == 'qualify': sys.exit(0)
rng = random.Random(measure.SEED)
orders = list(itertools.permutations(arms))
with (out/'timings.tsv').open('x', buffering=1) as f:
    writer = csv.writer(f, delimiter='\t',lineterminator='\n')
    writer.writerow(('trial','export','shape','address_mod64','position','arm','cpu','calls','elapsed_ns','digest'))
    for cycle in range(48//len(orders)):
        sched = {cell:rng.sample(orders,len(orders)) for cell in cells}
        for block in range(len(orders)):
            for cell in rng.sample(cells,len(cells)):
                mode,pad = cell
                digests = []
                for pos,arm in enumerate(sched[cell][block]):
                    ns,digest = invoke(arm,cell,calls[mode])
                    writer.writerow((cycle*len(orders)+block,name,modes[mode],pad,pos,arm,cpu,calls[mode],ns,digest))
                    digests.append(digest)
                if len(set(digests)) != 1: raise ValueError((cell,digests))
print(args.cc,args.suite,len(cells),'cells, 48 balanced groups per cell')
