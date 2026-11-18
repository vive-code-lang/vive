"""Focused frozen private scalar return inference and same-cache body changes.

Prepare only by default. No goldens are learned from observed compiler output.
"""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import time

PACKET = '1e492f5a1394bfd6e20a9377148dd8cff828da00'
sys.dont_write_bytecode = True


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def exact(left, right):
    return json.dumps(left, sort_keys=True, allow_nan=False) == json.dumps(right, sort_keys=True, allow_nan=False)


def stat(path):
    s = path.stat()
    return [s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns]


def wire(contract):
    return dict(contract, fingerprint=hashlib.sha256(json.dumps(
        contract, sort_keys=True, separators=(',', ':'), ensure_ascii=False).encode()).hexdigest())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('root', 'output', 'lake', 'cc'):
        parser.add_argument('--' + name, type=Path, required=True)
    for name in ('revision', 'tools-source'):
        parser.add_argument('--' + name, required=True)
    parser.add_argument('--execute', action='store_true')
    a = parser.parse_args()
    root, out = a.root.resolve(), a.output.resolve()
    require(a.output.is_absolute() and out != Path('/tmp') and out.is_relative_to('/tmp'),
            'fresh absolute /tmp child required')
    out.mkdir(parents=True, exist_ok=False)
    started = time.monotonic()
    report = dict(status='preparing', revision=a.revision, tools_source_declared=a.tools_source,
                  packet_revision=PACKET, commands=[], signatures={}, apis={}, reference=[], native=[],
                  cells=[], cache=[], retired=[])
    owned, code = [], 1
    cache = out / 'owned-package-cache'

    def save():
        (out / 'report.json').write_text(json.dumps(report, indent=2) + '\n')

    def git(*args):
        return subprocess.check_output(['git', *args], cwd=root, text=True).strip()

    try:
        require(sys.platform.startswith('linux'), 'Linux observer required')
        require(all(re.fullmatch('[0-9a-f]{40}', pin) for pin in (a.revision, a.tools_source)),
                'full source/tool commits required')
        require(git('rev-parse', 'HEAD') == a.revision and git('rev-parse', a.tools_source) == a.tools_source,
                'source/tool commit differs')
        require(all(p.is_absolute() and p.is_file() for p in (a.lake, a.cc)), 'absolute Lake and CC required')
        require(not a.cc.resolve().is_relative_to(root), 'system C compiler required')
        here = root / 'surface/tests/inference/private-scalar-returns'
        frozen = git('ls-tree', '-r', '--name-only', PACKET, '--', str(here.relative_to(root))).splitlines()
        require(len(frozen) == 13, 'exact original thirteen-file packet required')
        for name in frozen:
            require((root / name).read_bytes() == subprocess.check_output(['git', 'show', PACKET + ':' + name], cwd=root),
                    'frozen packet differs: ' + name)
        cases = json.loads((here / 'CASES.json').read_text())
        apis = json.loads((here / 'API-SELECTION.json').read_text())
        mutation = json.loads((here / 'CACHE.json').read_text())
        require(cases['schema'] == 'private-scalar-return-forecast-1' and len(cases['rows']) == 6
                and len(cases['treatments']) == 4, 'wrong main packet')
        entries = list(apis['entries'])
        grouped = {entry: [row for row in cases['rows'] if row['entry'] == entry] for entry in entries}
        require(set(entries) == {'grounded', 'checked', 'boolean'} and all(len(rows) == 2 for rows in grouped.values()),
                'three entries/two rows each required')
        host = root / cases['host']['path']
        observer = root / 'surface/tests/host-ordering/HostReference.lean'
        require(cases['host']['arity'] == 2 and cases['host']['symbol'] == 'vive_arithmetic_run'
                and cases['host']['sentinel'] == 987654321
                and cases['host']['canaries'] == [1234605616436508552, 9833440827789222417], 'frozen host ABI differs')
        origin = next(item for item in json.loads((here / 'ORIGINS.json').read_text())['sources']
                      if item['path'] == cases['host']['path'])
        require(sha(host) == origin['sha256'], 'existing scalar host changed')
        tools = {name: root / 'core/.lake/build/bin' / name
                 for name in ('vive', 'surfaceCompiler', 'nativeC', 'packageCore')}
        tools.update(lake=a.lake, lean=a.lake.parent / 'lean', cc=a.cc, python=Path(sys.executable).resolve())
        # Current committed source is guarded; historical compiler design hashes are
        # provenance, not a demand that the new implementation retain old bytes.
        selected = [root / p for p in frozen] + [host, observer, root / 'surface/vive', root / 'vive',
                    root / 'core/lean-toolchain', *sorted((root / 'core/runtime').rglob('*.h')),
                    *sorted((root / 'core/tools/packages').glob('*.py'))]
        blobs = {}
        for path in dict.fromkeys(selected):
            rel = str(path.relative_to(root))
            require(path.read_bytes() == subprocess.check_output(['git', 'show', a.revision + ':' + rel], cwd=root),
                    'tracked input differs: ' + rel)
            blobs[rel] = git('rev-parse', a.revision + ':' + rel)
        stats = {str(path): stat(path) for path in [*dict.fromkeys(selected), *tools.values(), Path(__file__).resolve()]}
        clients = {}
        cells = []
        for treatment, filename in cases['treatments'].items():
            directory = out / treatment
            directory.mkdir()
            source = directory / 'source.vive'
            source.write_bytes((here / filename).read_bytes())
            clients[treatment] = source
            stats[str(source)] = stat(source)
            for entry in entries:
                for calls in cases['call_modes']:
                    work = directory / entry / calls
                    work.mkdir(parents=True)
                    tape = work / 'inputs.json'
                    tape.write_text(json.dumps([dict(id=row['id'], procedure='surface_export',
                        inputs=[dict(kind='word', value=value) for value in row['inputs']])
                        for row in grouped[entry]]) + '\n')
                    stats[str(tape)] = stat(tape)
                    cells.append((treatment, entry, calls, work))
        package = out / 'owned-package'
        package.mkdir()
        source = package / 'source.vive'
        manifest = package / 'vive.toml'
        manifest.write_bytes((here / mutation['package_manifest']).read_bytes())
        stats[str(manifest)] = stat(manifest)
        original = (here / mutation['source']).read_bytes()
        old, new = (mutation['exact_body_edit'][key].encode() for key in ('replace_exact', 'with'))
        require(original.count(old) == mutation['exact_body_edit']['count'] == 1, 'exact body edit differs')
        versions = dict(original=original, changed=original.replace(old, new, 1))
        require(exact(mutation['selected_api_unchanged'], apis['cache_entry']), 'cache API literals conflict')
        require(all(mutation['public_header_unchanged'].encode() in value for value in versions.values()),
                'body edit changes public header')
        (out / 'scratch').mkdir()
        env = dict(os.environ, PYTHONDONTWRITEBYTECODE='1', VIVE_PACKAGE_CORE=str(tools['packageCore']),
                   TMPDIR=str(out / 'scratch'), PATH=os.environ.get('PATH', '') + os.pathsep + str(a.lake.parent))

        def guard():
            require(git('rev-parse', 'HEAD') == a.revision, 'HEAD changed')
            require(not git('status', '--porcelain', '--untracked-files=no', '--', 'core',
                            'surface/compiler', 'surface/tools', 'surface/vive', *blobs), 'tracked source changed')
            require(all(stat(Path(path)) == value for path, value in stats.items()), 'tool/input changed')

        def register(path):
            stats[str(path)] = stat(path)

        def run(label, argv):
            guard()
            argv = list(map(str, argv))
            item = dict(label=label, argv=argv, cwd=str(root / 'core'), expected_exit=0)
            start = time.monotonic()
            with subprocess.Popen(argv, cwd=root / 'core', env=env, text=True,
                                  stdout=subprocess.PIPE, stderr=subprocess.PIPE, start_new_session=True) as child:
                try:
                    stdout, stderr = child.communicate(timeout=240)
                except (subprocess.TimeoutExpired, KeyboardInterrupt) as error:
                    try:
                        os.killpg(child.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                    stdout, stderr = child.communicate()
                    item['interrupted'] = type(error).__name__
                item.update(exit=child.returncode, stdout=stdout, stderr=stderr, seconds=time.monotonic() - start)
            report['commands'].append(item)
            (out / (label + '.stdout')).write_text(stdout)
            (out / (label + '.stderr')).write_text(stderr)
            save()
            require(item['exit'] == 0 and not item.get('interrupted'), label + ': unexpected child status')
            guard()
            return stdout

        def private_signatures(label, path, expected):
            signatures = json.loads(run(label, [root / 'surface/vive', 'signature', path]))['signatures']
            by_name = {item['name']: item for item in signatures}
            require(len(by_name) == len(signatures), 'duplicate actual callable signature')
            for name, wanted in expected.items():
                actual = by_name[name]
                require(actual['public'] is False and actual['scope'] == 'local' and actual['kind'] == 'function'
                        and actual['type_params'] == [] and actual['failure'] == [], 'private monomorphic callable differs')
                require([p['type'] for p in actual['parameters']] == wanted['parameters']
                        and all(p['mode'] == 'val' for p in actual['parameters'])
                        and exact(actual['success'], [dict(name='result', type=wanted['result'])]),
                        name + ': exact inferred private contract differs')
            report['signatures'][label] = signatures
            save()

        def package_expected(expected):
            # Existing Package.Command run uses Opt.ProbeABI's scalar wire,
            # unlike HostReference's bool/words observation. Values stay frozen.
            require(expected['ok'] is True and len(expected['words']) == 1,
                    'cache packet requires one successful scalar word')
            return dict(status='ok', result=expected['words'][0])

        main_counts = dict(commands=20 + len(cells) * 10, Reference=48, native=96, cells=len(cells), ELFs=len(cells) * 2)
        expected_counts = dict(commands=main_counts['commands'] + 10, main=main_counts,
                               cache_commands=10, cache_runs=4, cache_distinct_states=2, histories=8)
        plan = dict(revision=a.revision, tools_source_declared=a.tools_source, packet_revision=PACKET,
                    input_blobs=blobs, counts=expected_counts, cases=cases, cache=mutation,
                    cache_route='Existing package run with frozen Surface manifest; explicit control qualifies route before candidate edits',
                    limits=['Six main manual histories reused across order/call-mode/optimization treatments; no extra history credit.',
                            'Original and restored cache states are the same independent history; no cache-hit or generation claim.',
                            'Source signatures are checked afresh each step; package runtime results test actual persistent cache invalidation.',
                            'No benchmark, archive campaign, native theorem, whole-agent gain or broader inference permission.'])
        (out / 'plan.json').write_text(json.dumps(plan, indent=2) + '\n')
        report['status'] = 'prepared'
        save()
        if not a.execute:
            code = 0
        else:
            report['status'] = 'running'
            # Establish the accepted module manifest and package runtime route first.
            source.write_bytes((here / mutation['control']).read_bytes())
            register(source)
            argv = [root / 'vive', 'package', 'run', package, '--cache', cache,
                    '--entry', 'private_return_cache.run', '--inputs', '0', '0']
            qualified = json.loads(run('cache-route-control', argv))
            require(exact(qualified, package_expected(mutation['same_cache_steps'][0]['expected'])), 'explicit package route not qualified')
            report['cache_route_qualified'] = True
            save()
            for treatment, path in clients.items():
                checked = json.loads(run(treatment + '-Source', [root / 'surface/vive', 'check', path]))
                require(checked['status'] == 'checked', 'Source not checked')
                private_signatures(treatment + '-signatures', path, cases['post_permission_private_types'])
                for entry in entries:
                    actual = json.loads(run(treatment + '-' + entry + '-API',
                                            [root / 'surface/vive', 'api', path, '--entry', entry]))
                    require(exact(actual, wire(apis['entries'][entry])), 'exact selected public API differs')
                    report['apis'][treatment + '-' + entry] = actual
            for treatment, entry, calls, work in cells:
                label = treatment + '-' + entry + '-' + calls
                core, generated = work / 'program.vive', work / 'native.c'
                run(label + '-emit', [root / 'surface/vive', 'emit-core-export', clients[treatment],
                                      '--entry', entry, '--calls', calls, '--output', core])
                register(core)
                run(label + '-Core', [tools['vive'], 'check', core])
                actuals = json.loads(run(label + '-Reference', [a.lake, 'env', 'lean', '--run',
                                                               observer, core, work / 'inputs.json']))
                require(len(actuals) == len(grouped[entry]), 'Reference batch incomplete')
                for literal, actual in zip(grouped[entry], actuals):
                    report['reference'].append(dict(treatment=treatment, entry=entry, calls=calls,
                                                     id=literal['id'], observed=actual))
                    save()
                    require(actual['id'] == literal['id'] and exact({k: actual[k] for k in ('ok', 'words')},
                            literal['expected']), 'frozen Reference bool/words differ')
                generated.write_text(run(label + '-nativeC', [tools['nativeC'], 'export', core,
                                                              'surface_export', 'vive_arithmetic_run']))
                register(generated)
                require(re.search(r'bool\s+vive_arithmetic_run\s*\(\s*(?:uint64_t\s+\w+\s*,\s*){2}uint64_t\s*\*\s*\w+\s*\)\s*\{',
                                  generated.read_text()), 'actual two-input/one-output prototype differs')
                report['cells'].append(dict(treatment=treatment, entry=entry, calls=calls,
                                            core_sha256=sha(core), c_sha256=sha(generated)))
                for opt in ('0', '2'):
                    binary = work / ('native-O' + opt)
                    owned.append(binary)
                    run(label + '-cc-O' + opt, [a.cc, '-std=c11', '-O' + opt, '-DVIVE_ARITHMETIC_ARITY=2',
                                               '-I', root / 'core/runtime', generated, host, '-o', binary])
                    register(binary)
                    for literal in grouped[entry]:
                        actual = json.loads(run(label + '-O' + opt + '-' + literal['id'], [binary, *literal['inputs']]))
                        report['native'].append(dict(treatment=treatment, entry=entry, calls=calls,
                                                      opt=opt, id=literal['id'], observed=actual))
                        save()
                        require(exact(actual, dict(literal['expected'], raw_words=literal['native_raw_words'])),
                                'frozen native bool/fullword/trap sentinel differs')
            for step in mutation['same_cache_steps']:
                source.write_bytes(versions[step['body']])
                register(source)
                private_signatures('cache-' + step['id'] + '-signatures', source,
                                   {'cache_leaf': dict(parameters=[], result=step['expected_private_result'])})
                actual_api = json.loads(run('cache-' + step['id'] + '-API',
                    [root / 'surface/vive', 'api', source, '--entry', step['entry']]))
                require(exact(actual_api, wire(apis['cache_entry'])), 'body edit changed selected public API')
                actual = json.loads(run('cache-' + step['id'] + '-run', argv))
                require(exact(actual, package_expected(step['expected'])), 'persistent package cache returned stale body/result')
                database = cache / 'packages.sqlite'
                require(database.is_file(), 'package run did not establish expected persistent cache route')
                report['cache'].append(dict(id=step['id'], source_sha256=sha(source), observed=actual,
                    api=actual_api, expected_private_result=step['expected_private_result'],
                    cache_path=str(cache), database_bytes=database.stat().st_size))
                save()
            require(source.read_bytes() == original, 'cache source not restored')
            require((len(report['commands']), len(report['reference']), len(report['native']),
                     len(report['cells']), len(owned), len(report['cache'])) == (270, 48, 96, 24, 48, 3),
                    'focused inference/cache matrix incomplete')
            require(Counter(item['exit'] for item in report['commands']) == {0: 270}, 'unexpected actual status')
            guard()
            report.update(status='passed', counts=expected_counts)
            code = 0
    except (Exception, KeyboardInterrupt) as error:
        report.update(status='failed', failure=str(error), failure_type=type(error).__name__)
    finally:
        if report['status'] == 'passed':
            try:
                for path in owned:
                    require(path.is_file() and not path.is_symlink() and path.resolve().is_relative_to(out),
                            'owned ELF retirement boundary differs')
                    s = path.stat()
                    report['retired'].append(dict(path=str(path), sha256=sha(path), bytes=s.st_size, allocated=s.st_blocks * 512))
                    path.unlink()
                report['retired_absent'] = all(not path.exists() for path in owned)
                require(report['retired_absent'], 'owned ELF remains')
                require(cache.parent == out and not cache.is_symlink(), 'owned cache retirement boundary differs')
                report['retired_cache'] = dict(path=str(cache), bytes=sum(p.stat().st_size for p in cache.rglob('*') if p.is_file()))
                shutil.rmtree(cache)
            except Exception as error:
                report.update(status='failed', retirement_failure=str(error))
                code = 1
        elif owned:
            report['retained_outputs'] = [str(path) for path in owned if path.exists()]
        report['seconds'] = time.monotonic() - started
        save()
        (out / 'actual.exit').write_text(str(code) + '\n')
        (out / 'summary.json').write_text(json.dumps(dict(status=report['status'], actual_exit=code,
            revision=a.revision, tools_source_declared=a.tools_source, counts=report.get('counts'),
            cache_route_qualified=report.get('cache_route_qualified'), retired_absent=report.get('retired_absent'),
            seconds=report['seconds']), indent=2) + '\n')
    print(json.dumps({key: report.get(key) for key in ('status', 'failure', 'counts')}))
    return code


if __name__ == '__main__':
    raise SystemExit(main())
