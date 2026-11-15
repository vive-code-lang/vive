"""Measure stock and full LTO on published Surface native export groups."""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import platform
import random
import re
import shutil
import statistics
import subprocess
import sys
from time import perf_counter_ns

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from inputs import materialize

CASES = {
    'media': ('surface/tests/algorithms/av1-sized-header/source.vive', ['header', 'window']),
    'search': ('surface/std/search.vive', ['lower', 'upper', 'bounds']),
}
ARMS = ('stock', 'lto')


def run(args, cwd, env=None):
    result = subprocess.run(list(map(str, args)), cwd=cwd, env=env, text=True, capture_output=True)
    if result.returncode:
        raise RuntimeError(f'{result.args} exited {result.returncode}\n{result.stdout}\n{result.stderr}')
    return result


def read(path):
    return json.loads(path.read_text())


def save(path, data):
    path.write_text(json.dumps(data, indent=2) + '\n')


def elapsed(function, *args):
    start = perf_counter_ns()
    result = function(*args)
    return perf_counter_ns() - start, result


def paired(rng, blocks, observe):
    orders = [ARMS if i % 2 == 0 else ARMS[::-1] for i in range(blocks)]
    rng.shuffle(orders)
    return [dict(order=order, **{arm: observe(arm) for arm in order}) for order in orders]


def summarize(rows, key, interval):
    stock, lto = ([row[arm][key] for row in rows] for arm in ARMS)
    ratios = [after / before for after, before in zip(lto, stock)]
    return dict(stock_ns=statistics.median(stock), lto_ns=statistics.median(lto),
                paired_ratio=statistics.median(ratios), paired_ratio_95=interval(ratios), blocks=len(rows))


def publish(root, case, opt, compiler, arm, output, save_units=False):
    source, entries = CASES[case]
    capture = output / 'compiler'
    output.mkdir(parents=True)
    env = dict(os.environ, CC=str(HERE / 'cc_probe.py'), STUDY_CC=compiler,
               STUDY_FLAGS=json.dumps(['-flto'] if arm == 'lto' else []), STUDY_PHASE=str(capture))
    if save_units:
        env['STUDY_SAVE_UNITS'] = '1'
    args = [root / 'surface/vive', 'build-lib', root / source, '--entries', *entries,
            '--calls', 'shared', '--opt', opt, '--output', output / 'bundle']
    wall, result = elapsed(run, args, root, env)
    (output / 'publisher.json').write_text(result.stdout)
    phase = read(capture / 'compile.json')
    if phase['exit'] or json.loads(result.stdout)['status'] != 'built':
        raise ValueError('native publisher did not complete')
    return dict(publisher_ns=wall, cc_ns=phase['elapsed_ns'])


def comparable_units(left, right):
    for directory in ('compiler', 'bundle'):
        def units(root):
            return {p.name: p.read_bytes() for p in (root / directory).iterdir()
                    if p.suffix in ('.h', '.c') or p.name.endswith('.api.json')}
        if units(left) != units(right):
            raise ValueError(f'generated C, headers or APIs differ in {directory}')


def executable(compiler, case, path):
    package = path / 'bundle'
    client = path / 'client'
    run([compiler, '-std=c11', '-D_POSIX_C_SOURCE=200809L', '-O2', '-I', package,
         HERE / (case + '.c'), '-L', package, '-Wl,-rpath,$ORIGIN/bundle', '-lvive', '-o', client], path)
    run([client, 'check'], path)
    return client


def inspect_elf(reader, elf, output):
    def capture(label, args):
        proc = run(args, output)
        (output / (label + '.txt')).write_text(proc.stdout)
        return proc
    info = reader.inspect(elf, elf.name, capture, 'readelf')
    raw = info.pop('raw')
    interpreter = re.search(r'Requesting program interpreter: ([^\]]+)', raw['segments'])
    info['interpreter'] = interpreter[1] if interpreter else None
    info['runpath'] = re.findall(r'\((?:RUNPATH|RPATH)\).*\[(.*?)\]', raw['dynamic'])
    return info


def deployment(root, case, inputs, path, reader):
    raw = path / 'elf'
    raw.mkdir()
    bundle, client = path / 'bundle', path / 'client'
    library = bundle / 'libvive.so'
    lib_info, client_info = [inspect_elf(reader, item, raw) for item in (library, client)]
    public = {s['name'] for s in lib_info['dynamic_symbols'] if s['defined'] and s['visibility'] == 'DEFAULT'}
    declared = {entry['symbol'] for entry in read(bundle / 'manifest.json')['entries']}
    if public != declared:
        raise ValueError(f'public symbols {public} differ from published exports {declared}')
    loader = run(['ldd', client], path).stdout
    (raw / 'ldd.txt').write_text(loader)
    resolved = {Path(name).resolve() for name in re.findall(r'(/[^\s]+)\s+\(0x', loader)}
    if library.resolve() not in resolved:
        raise ValueError(f'host failed to load the published library: {loader}')
    closure = {str(p): p.stat().st_size for p in sorted(resolved - {library.resolve()})}
    # Charge the app's separately distributed LGPL notice with the AV1 source port.
    notices = {}
    if case == 'media':
        notice = root / 'ports/ffmpeg/upstream/licenses/COPYING.LGPLv2.1'
        shutil.copyfile(notice, path / notice.name)
        notices[notice.name] = notice.stat().st_size
    members = {p.name: p.stat().st_size for p in sorted(bundle.iterdir())}
    installed = sum(members.values()) + client.stat().st_size + sum(notices.values())
    distribution = dict(bundle=members, consumer_bytes=client.stat().st_size, additional_license_bytes=notices,
                        program_files_bytes=installed, platform_files=closure,
                        installed_closure_bytes=installed + sum(closure.values()),
                        input_bytes={d['name']: Path(d['path']).stat().st_size for d in inputs})
    return dict(distribution=distribution, library=lib_info, consumer=client_info)


def call(client, data, route, rounds):
    wall, result = elapsed(run, [client, data['path'], route, rounds, data['digest']], client.parent)
    useful, digest = map(int, result.stdout.split())
    if digest != data['digest']:
        raise ValueError(f"wrong result for {data['name']}")
    return dict(process_ns=wall, work_ns=useful)


def compare(root, base, compiler, case, opt, inputs, args, interval, reader):
    rng = random.Random(f'{args.seed}/{compiler}/{case}/{opt}')
    products = {arm: base / arm for arm in ARMS}
    clients = {}
    deployment_details = {}
    for arm, path in products.items():
        publish(root, case, opt, compiler, arm, path, save_units=True)
        clients[arm] = executable(compiler, case, path)
        deployment_details[arm] = deployment(root, case, inputs, path, reader)
    comparable_units(*products.values())
    if clients['stock'].read_bytes() != clients['lto'].read_bytes():
        raise ValueError('paired consumer executables differ')
    save(base / 'products.json', deployment_details)

    def build(arm):
        temp = base / 'repeat' / arm
        row = publish(root, case, opt, compiler, arm, temp)
        shutil.rmtree(temp)
        return row

    builds = paired(rng, args.build_blocks, build)
    startup = paired(rng, args.blocks, lambda arm: {'ns': elapsed(run, [clients[arm], 'start'], base)[0]})
    save(base / 'builds.json', builds)
    save(base / 'startup.json', startup)
    results = [dict(metric=name, **summarize(rows, key, interval)) for name, rows, key in
               [('publish', builds, 'publisher_ns'), ('compile_link', builds, 'cc_ns'), ('startup', startup, 'ns')]]

    for data in inputs:
        for route in ([0, 1] if case == 'media' else [0]):
            name = f"{data['name']}.{route}"
            target = args.block_seconds * 1e9

            def observe(arm, rounds):
                return call(clients[arm], data, route, rounds)

            cold = paired(rng, args.blocks, lambda arm: observe(arm, 1))
            sample = max(1, round(target / min(row[arm]['work_ns'] for row in cold for arm in ARMS)))
            pilot = {arm: observe(arm, sample)['work_ns'] for arm in ARMS}
            rounds = max(1, round(target * sample / min(pilot.values())))
            samples = paired(rng, args.blocks, lambda arm: observe(arm, rounds))
            save(base / (name + '.json'), dict(data=data, route=route, rounds=rounds, cold=cold,
                                               calibration=dict(rounds=sample, ns=pilot), samples=samples))
            for metric, observations, count in [('first_work', cold, 1), ('steady_work', samples, rounds)]:
                timing = summarize(observations, 'work_ns', interval)
                for arm in ARMS:
                    timing[arm + '_ns_per_call'] = timing[arm + '_ns'] / (count * data['calls'])
                results.append(dict(metric=metric, name=name, **timing))
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('--root', type=Path, required=True)
    parser.add_argument('--cc', action='append', required=True)
    parser.add_argument('--cpu', type=int, required=True)
    parser.add_argument('--seed', type=int, default=4071115)
    parser.add_argument('--blocks', type=int, default=21)
    parser.add_argument('--build-blocks', type=int, default=9)
    parser.add_argument('--block-seconds', type=float, default=.03)
    args = parser.parse_args()
    root, out = args.root.resolve(), args.output.resolve()
    sys.path.insert(0, str(root))
    from benchmarks.measure import median_interval
    spec = importlib.util.spec_from_file_location('elf_observation', root / 'surface/tests/build/compact-layout/elf_observation.py')
    reader = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(reader)
    out.mkdir()
    allowed = sorted(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {args.cpu})
    inputs = materialize(root, out / 'inputs')
    for family in inputs.values():
        for dataset in family:
            dataset['path'] = str(out / 'inputs' / dataset['name'])
    save(out / 'inputs.json', inputs)
    host = dict(platform=platform.platform(), cpu=args.cpu, seed=args.seed,
                lscpu=json.loads(run(['lscpu', '-J'], root).stdout), load_start=os.getloadavg(),
                git=run(['git', 'rev-parse', 'HEAD'], root).stdout.strip(), allowed_cpus=allowed,
                bound_cpus=sorted(os.sched_getaffinity(0)),
                smt_siblings=Path(f'/sys/devices/system/cpu/cpu{args.cpu}/topology/thread_siblings_list').read_text().strip(),
                tools={x: run([x, '--version'], root).stdout for x in [*args.cc, 'ld', 'ldd', 'readelf']})
    save(out / 'conditions.json', host)
    summary = {}
    for cc in args.cc:
        for case in CASES:
            for opt in ('2', 's'):
                key = f'{cc}/{case}/O{opt}'
                summary[key] = compare(root, out / key, shutil.which(cc), case, opt, inputs[case], args,
                                       median_interval, reader)
                save(out / 'summary.json', summary)
                print(key, 'complete', flush=True)
    host['load_end'] = os.getloadavg()
    save(out / 'conditions.json', host)


if __name__ == '__main__':
    main()
