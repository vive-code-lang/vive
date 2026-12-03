"""Measure cold package admission or native edits across many exports."""
import argparse
import ctypes
import json
import os
from pathlib import Path
import resource
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT))
from benchmarks.process_memory import rss_bytes


def graph(work, family, size, diamond):
    for i in range(size):
        deps = [i - 1] if i else []
        if diamond and i % 3 == 2 and i + 1 < size:
            deps = [i - 2]
        if diamond and i and i % 3 == 0:
            deps.insert(0, i - 2)
        pkg = work / f'p{i}'
        pkg.mkdir()
        manifest = f'[package]\nname="p{i}"\nversion="1"\n[dependencies]\n'
        manifest += ''.join(f'p{d}="../p{d}"\n' for d in deps)
        name = f'f{i}'
        if family == 'logical':
            name = f'm{i}.f'
            manifest += f'[[module]]\nname="m{i}"\nsurface=["lib.vive"]\n'
            src = f'module m{i}; ' + ''.join(f'import m{d} as a{d}; ' for d in deps)
            expr = ' == '.join(f'a{d}.f(x)' for d in deps) or 'x'
            src += f'pub f(x:Bool)->Bool {{ return {expr}; }}'
        elif family == 'policy':
            src = '' if i else """method pick<T> in r:ref<T> x:word out?:word ok = out err =
proc apply<T> in r:ref<T> x:word out?:word ok = out err =
  call pick<T> r x out ?
  return ok
end
"""
            src += f"""record Policy{i}
private proc choose in r:ref<Policy{i}> x:word out?:word ok = out err =
  set out x
  return ok
end
bind pick<Policy{i}> choose
proc {name} in x:word out?:word ok = out err =
  locals p:Policy{i} r:ref<Policy{i}> y:word z:word
  pack p
  ref.local r p
  call apply<Policy{i}> r x y else refused
  drop r
  drop p
"""
            src += ''.join(f'  call f{d} y z ?\n  set y z\n  drop z\n' for d in deps)
            src += '  set out y\n  return ok\nrefused:\n  drop r\n  drop p\n  return err\nend\n'
        else:
            expr = ' +% '.join(f'f{d}(x)' for d in deps) or 'x'
            src = f'proc {name} in val x:word out?:word ok = out err =\nsurface {{\nreturn {expr};\n}}\nend\n'
        if i == size - 1:
            manifest += f'[exports]\n"{name}"="vive_graph"\n'
        (pkg / 'lib.vive').write_text(src)
        (pkg / 'vive.toml').write_text(manifest)
    return pkg


def cold(core, work, app, expected):
    sys.path.insert(0, str(core / 'tools/packages'))
    from admission import admit
    from cache import Store, stamp
    from compiler import package_compiler
    from manifest import resolve

    exe = core / '.lake/build/bin/packageCore'
    packages = resolve(app, ())
    stats = dict(checked=[], reused=[], admitted_packages=[], refreshed_packages=[])
    store = Store(work / 'cache', packages[-1].path, exe)
    with package_compiler(exe) as run:
        requests = []

        def call(mode, src, dest):
            requests.append(len(json.loads(Path(src).read_bytes())['imports']))
            run(mode, src, dest)

        start = time.perf_counter()
        admit(packages, call, [str(exe), stamp(exe)], store, work, stats)
        store.commit()
        seconds = time.perf_counter() - start
    store.close()
    assert len(stats['admitted_packages']) == len(packages) and len(stats['checked']) == expected, stats
    return dict(checked=expected, seconds=seconds, imports=sum(requests), requests=len(requests),
                driver_peak_bytes=rss_bytes(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss),
                largest_compiler_peak_bytes=rss_bytes(resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss))


def measure(command, env):
    with tempfile.TemporaryFile() as out:
        start = time.perf_counter()
        with subprocess.Popen(command, stdout=out, env=env) as child:
            _, status, usage = os.wait4(child.pid, 0)
            wall = time.perf_counter() - start
            child.returncode = os.waitstatus_to_exitcode(status)
            if child.returncode:
                raise subprocess.CalledProcessError(child.returncode, command)
        out.seek(0)
        return json.load(out), dict(wall_seconds=wall, cpu_seconds=usage.ru_utime + usage.ru_stime,
                                    peak_bytes=rss_bytes(usage.ru_maxrss))


def edits(work, shape, size, count, tools, *, admit_only=False):
    entries = [f'entry{i}' for i in range(size)]
    (work / 'vive.toml').write_text('[package]\nname="measure"\nversion="1"\n[exports]\n' +
                                    ''.join(f'{n}="vive_{n}"\n' for n in entries))
    frame = ' in n:word out?:word ok = out err =\n'
    fanout = shape == 'fanout'
    src = ('private proc bump<T> in value:T copy?:T out?:word ok = copy out err =\n'
           '  dup copy value\n  set out 7\n' if fanout else 'private proc bump' + frame + '  add out n 7\n')
    src += '  return ok\nend\n'
    for i, name in enumerate(entries):
        target = entries[i-1] if i else 'bump'
        call = 'locals copied:word\n  call bump<word> n copied out ?' if fanout else f'call {target} n out ?'
        src += f'proc {name}{frame}  {call}\n  return ok\nend\n'
    rows = []
    word = ctypes.c_uint64
    for i in range(count + 1):
        delta = 7 + i % 2
        (work / 'lib.vive').write_text(src.replace(' 7\n', f' {delta}\n'))
        for arm in (tools if i % 2 else reversed(tools)):
            library = work / arm / str(i) / 'client.so'
            phase = 'check' if admit_only else 'build'
            command = [sys.executable, tools[arm] / 'tools/packages/build.py', phase, work,
                       '--cache', work / arm / 'cache']
            if not admit_only:
                command.extend(['-o', library])
            env = dict(os.environ, VIVE_PACKAGE_CORE=str(tools[arm] / '.lake/build/bin/packageCore'))
            stats, clocks = measure(command, env)
            rows.append(dict(arm=arm, edit=i, phase=phase, **clocks, check_seconds=stats['check_seconds'],
                             plan_seconds=stats.get('plan_seconds'),
                             **{k:len(stats[k]) for k in ('checked','reused','planned','optimized','objects') if k in stats}))
            if admit_only:
                continue
            lib = ctypes.CDLL(str(library))
            for name in entries:
                call = getattr(lib, 'vive_' + name)
                call.argtypes, call.restype = [word, ctypes.POINTER(word)], ctypes.c_bool
                value = word()
                assert call(2, value) and value.value == (delta if fanout else delta + 2), (arm, i, name)
    return dict(exports=size, samples=rows)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('family', choices=['word', 'logical', 'policy', 'native'])
    parser.add_argument('shape', choices=['chain', 'diamond', 'fanout'])
    parser.add_argument('size', type=int, help='package count (3k+1 for k diamonds) or native export count')
    parser.add_argument('--core', type=Path, default=ROOT / 'core', help='matching driver and built packageCore')
    parser.add_argument('--compare-core', type=Path, help='interleave native edits with another built Core checkout')
    parser.add_argument('--edits', type=int, default=12, help='private body edits after the cold native build')
    parser.add_argument('--admit-only', action='store_true', help='stop native graphs after checking and publishing summaries')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='vive-package-graph-') as tmp:
        work = Path(tmp)
        if args.family == 'native':
            if args.shape == 'diamond':
                parser.error('native edits use chain or fanout')
            tools = {'before': args.compare_core.resolve()} if args.compare_core else {}
            tools['current'] = args.core.resolve()
            row = edits(work, args.shape, args.size, args.edits, tools, admit_only=args.admit_only)
        else:
            if args.shape == 'fanout':
                parser.error('cold admission uses chain or diamond')
            app = graph(work, args.family, args.size, args.shape == 'diamond')
            expected = 2 * args.size + 2 if args.family == 'policy' else args.size
            row = dict(packages=args.size, **cold(args.core.resolve(), work, app, expected))
        print(json.dumps(dict(family=args.family, shape=args.shape, **row)))
