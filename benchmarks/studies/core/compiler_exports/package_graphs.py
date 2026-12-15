"""Measure package admission and edits as a graph or a private signature grows."""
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
        manifest = f'[package]\nlanguage="1"\nname="p{i}"\nversion="1"\n[dependencies]\n'
        manifest += ''.join(f'p{d}="../p{d}"\n' for d in deps)
        name = f'g{i}'
        if family == 'logical':
            name = f'm{i}.f'
            manifest += f'[[module]]\nname="m{i}"\nsources=["lib.vive"]\n'
            src = ''.join(f'import p{d}.m{d} as a{d}\n' for d in deps)
            expr = ' == '.join(f'a{d}.f(x)?' for d in deps) or 'x'
            src += f'pub fn f(x:bool):bool => {expr}\n'
        elif family == 'policy':
            src = f'pub import p{deps[0]} (pick, apply)\n' if i else """pub method pick<T> in r:ref<T> x:word out?:word ok = out err =
pub proc apply<T> in r:ref<T> x:word out?:word ok = out err =
  call pick<T> r x out ?
  return ok
end
"""
            src += ''.join(f'import p{d} (g{d})\n' for d in deps)
            src += f"""record Policy{i}
proc choose in r:ref<Policy{i}> x:word out?:word ok = out err =
  set out x
  return ok
end
bind pick<Policy{i}> choose
pub proc {name} in x:word out?:word ok = out err =
  locals p:Policy{i} r:ref<Policy{i}> y:word z:word
  pack p
  ref.local r p
  call apply<Policy{i}> r x y else refused
  drop r
  drop p
"""
            src += ''.join(f'  call g{d} y z ?\n  set y z\n  drop z\n' for d in deps)
            src += '  set out y\n  return ok\nrefused:\n  drop r\n  drop p\n  return err\nend\n'
        else:
            src = ''.join(f'import p{d} (g{d})\n' for d in deps)
            expr = ' +% '.join(f'g{d}(x)?' for d in deps) or 'x'
            src += f'pub fn {name}(val x:word) -> out:word => {expr}\n'
        if i == size - 1:
            manifest += f'[exports]\n"{name}"="vive_graph"\n'
        (pkg / 'lib.vive').write_text(src)
        (pkg / 'vive.toml').write_text(manifest)
    return pkg


def cold(core, work, app, expected):
    # Older comparison revisions import their sibling modules by bare name.
    sys.path[:0] = [str(core), str(core / 'tools/packages')]
    from tools.packages.admission import admit
    from tools.packages.cache import Store, stamp
    from tools.packages.compiler import package_compiler
    from tools.packages.manifest import resolve

    exe = core / '.lake/build/bin/packageCore'
    packages = resolve(app, ())
    stats = dict(checked=[], reused=[], admitted_packages=[], refreshed_packages=[])
    store = Store(work / 'cache', packages[-1].path, exe)
    with package_compiler(exe) as run:
        requests = []

        def call(mode, src, dest, *args):
            requests.append(len(json.loads(Path(src).read_bytes())['imports']))
            run(mode, src, dest, *args)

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


def forwarded(width, checked):
    inputs = " ".join(f"x{i}" for i in range(width))
    readings = " ".join(f"w{i}" for i in range(width))
    steps = ", ".join(["tick(edit count)?"] * width)
    args = ", ".join(["n"] * width)
    return f"""fn tick(edit count:word) -> next:word
  count {'+=' if checked else '+%='} 7
  return count
fn first<T>({inputs}:T, {readings}:word) -> result:T => x0
fn advance<T>({inputs}:T, edit count:word) -> result:T
  return first(.., {steps})?
pub fn entry0(n:word) -> result:word
  count := n
  saved := advance<word>({args}, edit count)?
  return saved +% count
"""


def native_source(shape, size):
    if shape == 'records':
        src = ['record Row0 repr C tag:u8 derive copy forget']
        src.extend(f'record Row{i} repr C left right:Row{i-1} derive copy forget' for i in range(1, size + 1))
        src += ['fn footprint<T>() -> n:word => sizeof<T>() + 7',
                f'pub fn entry0() -> n:word => footprint<Row{size}>()?']
        return ['entry0'], '\n'.join(src) + '\n'
    if shape in ('wrapping', 'checked'):
        return ['entry0'], forwarded(size, shape == 'checked')
    if shape in ('inputs', 'values'):
        names = [f'x{i}' for i in range(size)]
        if shape == 'values':
            header = f"signature Inputs val {' '.join(names)}\nfn add_inputs ..Inputs"
            call = "pub fn entry0 ..Inputs -> result => add_inputs(..)?\n"
        else:
            header, call = f"pub fn entry0 {' '.join(names)}", ""
        body = ''.join(f'  result += {name}\n' for name in names)
        return ['entry0'], f"places: word\narithmetic wrapping\n{header} -> result\n  result = 7\n{body}{call}"
    entries = [f'entry{i}' for i in range(size)]
    frame = ' in n:word out?:word ok = out err =\n'
    fanout = shape == 'fanout'
    src = ('proc bump<T> in value:T copy?:T out?:word ok = copy out err =\n'
           '  dup copy value\n  set out 7\n' if fanout else 'proc bump' + frame + '  add out n 7\n')
    src += '  return ok\nend\n'
    for i, name in enumerate(entries):
        target = entries[i-1] if i else 'bump'
        call = 'locals copied:word\n  call bump<word> n copied out ?' if fanout else f'call {target} n out ?'
        src += f'pub proc {name}{frame}  {call}\n  return ok\nend\n'
    return entries, src


def probes(shape, size, delta):
    if shape in ('inputs', 'values'):
        args = tuple(range(size))
        yield args, (delta + sum(args)) % 2**64
    elif shape == 'records':
        yield (), (1 << size) + delta
    elif shape in ('wrapping', 'checked'):
        boundary = 2**64 - size * delta
        for n in (2, boundary - 1, boundary):
            refuses = shape == 'checked' and n == boundary
            yield (n,), None if refuses else (2 * n + size * delta) % 2**64
    else:
        yield (2,), delta if shape == 'fanout' else delta + 2


def build(core, work, cache, library):
    phase = 'build' if library else 'check'
    if core.is_dir():
        command = [sys.executable, core / 'tools/packages/build.py']
        env = dict(os.environ, VIVE_PACKAGE_CORE=str(core / '.lake/build/bin/packageCore'))
    else:
        command = [core, 'package']
        env = os.environ
    command.extend([phase, work, '--cache', cache])
    if library:
        command.extend(['-o', library])
    stats, clocks = measure(command, env)
    return dict(phase=phase, **clocks, check_seconds=stats['check_seconds'],
                plan_seconds=stats.get('plan_seconds'),
                **{k:len(stats[k]) for k in ('checked','reused','planned','optimized','objects') if k in stats})


def verify(library, entries, shape, size, delta):
    word = ctypes.c_uint64
    lib = ctypes.CDLL(str(library))
    for name in entries:
        call = getattr(lib, 'vive_' + name)
        call.restype = ctypes.c_bool
        for args, expected in probes(shape, size, delta):
            call.argtypes = [word] * len(args) + [ctypes.POINTER(word)]
            value = word(19)
            ok = call(*args, value)
            want = (False, 19) if expected is None else (True, expected)
            assert (ok, value.value) == want, (library, name, args, ok, value.value, want)


def edits(work, shape, size, count, tools, *, admit_only=False):
    entries, src = native_source(shape, size)
    (work / 'vive.toml').write_text('[package]\nlanguage="1"\nname="measure"\nversion="1"\n[exports]\n' +
                                    ''.join(f'{n}="vive_{n}"\n' for n in entries))
    rows = []
    for i in range(count + 1):
        delta = 7 + i % 2
        (work / 'lib.vive').write_text(src.replace(' 7\n', f' {delta}\n'))
        for arm in (tools if i % 2 else reversed(tools)):
            library = work / arm / str(i) / 'client.so'
            stats = build(tools[arm], work, work / arm / 'cache', None if admit_only else library)
            rows.append(dict(arm=arm, edit=i, **stats))
            if not admit_only:
                verify(library, entries, shape, size, delta)
    return dict(size=size, exports=len(entries), samples=rows)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('family', choices=['word', 'logical', 'policy', 'native'])
    parser.add_argument('shape', choices=['chain', 'diamond', 'fanout', 'inputs', 'values', 'wrapping', 'checked', 'records'])
    parser.add_argument('size', type=int, help='packages (3k+1 for k diamonds), exports, inputs or record depth')
    parser.add_argument('--core', type=Path, default=ROOT / 'core', help='built Core directory or installed vive command for native edits')
    parser.add_argument('--compare-core', type=Path, help='interleave native edits with another Core directory or vive command')
    parser.add_argument('--edits', type=int, default=12, help='private body edits after the cold native build')
    parser.add_argument('--admit-only', action='store_true', help='stop native graphs after checking and publishing summaries')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='vive-package-graph-') as tmp:
        work = Path(tmp)
        if args.family == 'native':
            if args.shape == 'diamond':
                parser.error('native edits use chain, fanout, inputs, values, wrapping, checked or records')
            tools = {'before': args.compare_core.resolve()} if args.compare_core else {}
            tools['current'] = args.core.resolve()
            row = edits(work, args.shape, args.size, args.edits, tools, admit_only=args.admit_only)
        else:
            if args.shape not in ('chain', 'diamond'):
                parser.error('cold admission uses chain or diamond')
            app = graph(work, args.family, args.size, args.shape == 'diamond')
            expected = 2 * args.size + 2 if args.family == 'policy' else args.size
            row = dict(packages=args.size, **cold(args.core.resolve(), work, app, expected))
        print(json.dumps(dict(family=args.family, shape=args.shape, **row)))
