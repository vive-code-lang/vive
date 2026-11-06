"""Seven separately frozen combined bridge causes; no public authority."""
import argparse
import base64
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys
sys.dont_write_bytecode = True
from installation import HERE, FREEZE, COMPILER, capture, git, blob, canonical, write, require
from check import selection, verify_facts, same
from integrity import expected_dependencies, verify_dependencies

ROOT = next(p for p in Path(__file__).resolve().parents if (p / 'AGENTS.md').is_file() and (p / 'surface/vive').is_file())
BASELINE = 'eff28c08313aff05e133bcaa17e673047f3c84f8'
CASES = '1bc8ba23b'
FINAL = "            current = _decode(query, request['provider'], anchor, limits)\n"
COLLECT = '            facts = collect_entry(checked, index, site, max_bindings=limits[\'max_bindings\'],\n'


def changed_installation(installed, original_metadata, directory, module, transform):
    profile = json.loads((installed / 'profile.json').read_text())
    bundle = json.loads((installed / 'bundle.json').read_text())
    row = next(r for r in bundle['members'] if r['module'] == module)
    raw = base64.b64decode(row['source_b64'], validate=True)
    modified = transform(raw)
    require(type(modified) is bytes and modified != raw, 'empty source mutation')
    approved = blob(modified)
    next(r for r in profile['members'] if r['module'] == module)['blob'] = approved
    row['source_b64'] = base64.b64encode(modified).decode('ascii')
    metadata = deepcopy(original_metadata)
    metadata['installation'] = blob(canonical(profile))
    changed = next(r for r in metadata['members'] if r['module'] == module)
    changed['original_origin'] = dict(git=changed.pop('git'), physical=changed.pop('physical'),
                                      blob=changed['blob'])
    changed.update(blob=approved, variant_source='changed-member.py')
    metadata['original_capture_revision'] = metadata.pop('producing_revision')
    metadata['change'] = dict(module=module, original_blob=blob(raw), approved_blob=approved,
        classification='trusted separately approved test member; transform is receiver at report.source_revision')
    require(metadata['installation'] != original_metadata['installation'], 'unchanged installation')
    directory.mkdir(); write(directory / 'profile.json', profile); write(directory / 'bundle.json', bundle)
    write(directory / 'manifest.json', metadata); (directory / 'changed-member.py').write_bytes(modified)
    return directory, metadata


def inject(raw, boundary, code):
    require(raw.count(boundary.encode()) == 1, 'reviewed worker boundary changed')
    prefix = ''.join('            ' + line + '\n' for line in code.splitlines())
    return raw.replace(boundary.encode(), (prefix + boundary).encode(), 1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('artifact', 'build-record', 'output'):
        parser.add_argument('--' + name, type=Path, required=True)
    parser.add_argument('--source-revision', required=True)
    args = parser.parse_args(); out = args.output.absolute()
    require(Path(__file__).resolve() == ROOT / HERE / 'combined.py', 'use maintained committed receiver')
    require(out.resolve() == out and not out.exists(), 'use new canonical output directory')
    out.mkdir(mode=0o700)
    guarded = [HERE, 'surface/tools/captured_loader.py', 'surface/tools/sealed_query.py',
               'surface/tools/checked_snapshot.py']
    def guard():
        same(git(ROOT, 'rev-parse', 'HEAD').decode().strip(), args.source_revision, 'HEAD changed')
        same(git(ROOT, 'status', '--porcelain', '--', *guarded), b'', 'dirty combined dependency')
        for name in ('worker.py', 'profile_data.py', 'installation.py'):
            same((ROOT / HERE / name).read_bytes(), git(ROOT, 'show', BASELINE + ':' + HERE + name), 'baseline changed')
    guard()
    frozen = git(ROOT, 'show', CASES + ':' + HERE + 'combined-cases.json')
    cases = json.loads(frozen)['cases']; require([c['id'] for c in cases] == ['C0' + str(i) for i in range(1,8)], 'wrong frozen cohort')
    (out / 'combined-cases.json').write_bytes(frozen)
    bridge = json.loads(git(ROOT, 'show', FREEZE + ':' + HERE + 'oracle.json'))
    original = bridge['source_oracle']; raw_oracle = git(ROOT, 'show', original['git'] + ':' + original['path'])
    same(blob(raw_oracle), original['blob'], 'wrong independent Source oracle')
    oracle = json.loads(raw_oracle); (out / 'source-oracle.json').write_bytes(raw_oracle)
    source_bytes = ('\n'.join(oracle['fixtures']['client.vive']) + '\n').encode('utf-8')
    provider_bytes = git(ROOT, 'show', COMPILER + ':' + bridge['providers']['ordinary'])
    invalid_bytes = git(ROOT, 'show', BASELINE + ':surface/tests/context/checked-snapshot/native/invalid-body.vive')
    same(invalid_bytes, b'proc broken in x:word ok x err x\n  set missing 0\n  return ok\nend\n', 'changed checked rejection fixture')
    artifact, record = args.artifact.resolve(strict=True), args.build_record.resolve(strict=True)
    approval = bridge['providers']['artifact']
    artifact_raw, record_raw = artifact.read_bytes(), record.read_bytes()
    same((len(artifact_raw), blob(artifact_raw), blob(record_raw)),
         (approval['bytes'], approval['blob'], approval['record_blob']), 'wrong approved inputs')
    base = out / 'base'; base.mkdir(); installed, metadata = capture(ROOT, BASELINE, base)
    report = dict(status='running', source_revision=args.source_revision, cases_revision=CASES,
        worker_revision=BASELINE, cases=[], actors=[], first_failure=None,
        limits='Seven finite informed combined causes. No builds/provider operations/client execution; '
               'B06 and public basis/edit/cost gates stay open. Pass-through final executor observation is not an independent process counter.')
    def save(): write(out / 'report.json', report)
    def invoke(directory, selected_install, selected_metadata, request, cwd):
        guard(); directory.mkdir(); write(directory / 'request.json', request)
        command = [sys.executable, '-I', '-S', '-B', *(['-O'] if sys.flags.optimize else []),
                   str(installed / 'captured_loader.py'), str(selected_install / 'profile.json'),
                   str(selected_install / 'bundle.json'), str(directory / 'request.json')]
        actor = dict(label=directory.relative_to(out).as_posix(), argv=command, cwd=str(cwd),
                     environment=dict(LC_ALL='C', TZ='UTC'), outcome='attempted')
        report['actors'].append(actor); save(); write(directory / 'process.json', actor)
        try:
            process = subprocess.run(command, cwd=cwd, env=actor['environment'], capture_output=True, timeout=60)
        except BaseException as error:
            (directory / 'stdout.bin').write_bytes(getattr(error,'stdout',b'') or b'')
            (directory / 'stderr.bin').write_bytes(getattr(error,'stderr',b'') or b'')
            actor['outcome'] = type(error).__name__; write(directory / 'process.json', actor); save(); raise
        (directory / 'stdout.bin').write_bytes(process.stdout); (directory / 'stderr.bin').write_bytes(process.stderr)
        actor.update(outcome='completed', returncode=process.returncode); write(directory / 'process.json', actor); save()
        require(process.returncode == 0 and not process.stderr and process.stdout.count(b'\n') == 1
                and process.stdout.endswith(b'\n') and len(process.stdout) <= 16384, 'worker/frame failure')
        reply = json.loads(process.stdout)
        same((reply['status'], reply['installation'], reply['configured_members']),
             ('ok', selected_metadata['installation'], 38), 'wrong installation')
        same([reply['runtime'][k] for k in ('isolated','no_site','dont_write_bytecode','optimize')],
             [1,1,1,sys.flags.optimize], 'wrong runtime')
        same(reply['result']['core_admission'], 'not-run', 'query became client admission')
        guard(); return reply['result']
    def positive(result, request, selected_install, selected_metadata, selected_name):
        same(result['status'], 'collected-internal-captured-bridge', 'positive precondition failed')
        require(result['public_basis'] is False and 'custody_basis' not in result, 'invented public basis')
        state = next(s for s in bridge['source_oracle']['expected_states'] if s['select'] == selected_name)
        verify_facts(result['facts'], state, oracle, Path(request['source']))
        bundle = json.loads((selected_install / 'bundle.json').read_text())
        verify_dependencies(result['dependencies'], expected_dependencies(request, selected_metadata, bundle))
    save()
    try:
        for case in cases:
            guard(); directory = out / case['id']; directory.mkdir()
            source, provider = directory / 'client.vive', directory / 'provider.vive'
            source.write_bytes(source_bytes); provider.write_bytes(provider_bytes)
            selected_name = case.get('selection', 'relay-return')
            request = dict(schema='internal-captured-bridge-request/1', source=str(source), provider=str(provider),
                artifact=str(artifact), build_record=str(record), selection=selection(oracle, selected_name))
            actual_install, actual_metadata = installed, metadata
            baseline = invoke(directory / 'baseline', installed, metadata, request, ROOT)
            positive(baseline, request, installed, metadata, selected_name)
            if case['id'] == 'C01':
                (directory / 'invalid-body.vive').write_bytes(invalid_bytes)
                code = "\n".join([
                    "Path(request['provider']).write_bytes(%r)" % invalid_bytes,
                    'real_execute = query._execute',
                    'def observed_execute(*a, **kw):',
                    '    stdout, stderr, status = real_execute(*a, **kw)',
                    '    Path(%r).write_bytes(stdout)' % str(directory / 'inner-stdout.bin'),
                    '    Path(%r).write_bytes(stderr)' % str(directory / 'inner-stderr.bin'),
                    '    Path(%r).write_text(str(status))' % str(directory / 'inner-status.txt'),
                    '    return stdout, stderr, status',
                    'query._execute = observed_execute'])
                actual_install, actual_metadata = changed_installation(installed, metadata, directory / 'variant',
                    'surface.tools.worker', lambda raw: inject(raw, FINAL, code))
            elif case['id'] == 'C02':
                actual_install, actual_metadata = changed_installation(installed, metadata, directory / 'variant',
                    'surface.tools.worker', lambda raw: inject(raw, FINAL, 'query.close()'))
            elif case['id'] == 'C03':
                checkout = directory / 'mutable-checkout'; checkout.mkdir()
                bundle = json.loads((installed / 'bundle.json').read_text())
                for row in bundle['members']:
                    if row['module'].startswith('surface.compiler'):
                        p = next(p for p in metadata['members'] if p['module'] == row['module'])
                        target = checkout / p['logical']; target.parent.mkdir(parents=True, exist_ok=True)
                        target.write_bytes(base64.b64decode(row['source_b64'], validate=True))
                (checkout / 'surface/__init__.py').write_text('')
                poisoned = checkout / 'surface/compiler/ownership.py'
                poisoned.write_text("raise RuntimeError('mutable-checkout-B-sentinel')\n")
                (checkout / 'surface/compiler/inference.py').unlink()
                command = [sys.executable, '-I', '-S', '-B', '-c',
                    'import sys; sys.path.insert(0, ' + repr(str(checkout)) + '); import surface.compiler.ownership']
                control = subprocess.run(command, cwd=checkout, capture_output=True, timeout=10,
                                         env=dict(LC_ALL='C', TZ='UTC'))
                write(directory / 'ordinary-process.json', dict(argv=command, cwd=str(checkout), returncode=control.returncode))
                (directory / 'ordinary-stdout.bin').write_bytes(control.stdout)
                (directory / 'ordinary-stderr.bin').write_bytes(control.stderr)
                require(control.returncode == 1 and b'mutable-checkout-B-sentinel' in control.stderr,
                        'ordinary import did not encounter disk divergence')
                actual = invoke(directory / 'offered', installed, metadata, request, checkout)
                positive(actual, request, installed, metadata, selected_name)
                same(actual, baseline, 'installation A changed because unrelated disk B changed')
            elif case['id'] == 'C04':
                damaged = bytearray(artifact_raw); offset = len(damaged) - 1; damaged[offset] ^= 1
                offered = directory / 'damaged.elf'; offered.write_bytes(damaged)
                write(directory / 'artifact-mutation.json', dict(original_blob=blob(artifact_raw),
                    offered_blob=blob(damaged), bytes=len(damaged), offset=offset,
                    old=artifact_raw[offset], new=damaged[offset], reconstruct='Copy exact approved artifact; replace byte at offset with new.'))
                request = dict(request, artifact=str(offered))
            elif case['id'] == 'C05':
                offered = directory / 'changed-record.json'; offered.write_bytes(record_raw + b'\n')
                same(json.loads(offered.read_bytes()), json.loads(record_raw), 'record changed parsed meanings')
                request = dict(request, build_record=str(offered))
            elif case['id'] == 'C06':
                actual_install, actual_metadata = changed_installation(installed, metadata, directory / 'variant',
                    'surface.compiler.model', lambda raw: raw + b'\n# Consistent transport; not the fixed approved compiler.\n')
            elif case['id'] == 'C07':
                marker = directory / 'selected-entry.txt'
                code = "\n".join([
                    "normal_walk = collect_entry.__globals__['check_ownership']",
                    'def observed_walk(model, **options):',
                    "    entry_observer = options['entry_observer']",
                    '    def observe(fn, node, *rest):',
                    '        entry_observer(fn, node, *rest)',
                    '        if fn is site.function and node is site.node:',
                    '            Path(%r).write_text(\'selected-entry-observed\\n\')' % str(marker),
                    "    return normal_walk(model, **dict(options, entry_observer=observe))",
                    "collect_entry.__globals__['check_ownership'] = observed_walk"])
                actual_install, actual_metadata = changed_installation(installed, metadata, directory / 'variant',
                    'surface.tools.worker', lambda raw: inject(raw, COLLECT, code))
                checked_baseline = invoke(directory / 'observed-baseline', actual_install, actual_metadata, request, ROOT)
                positive(checked_baseline, request, actual_install, actual_metadata, selected_name)
                same(marker.read_bytes(), b'selected-entry-observed\n', 'selected entry not observed in control')
                marker.unlink(); request = dict(request, limits=dict(max_walk_entries=2))
            if case['id'] != 'C03':
                actual = invoke(directory / 'offered', actual_install, actual_metadata, request, ROOT)
                same((actual['status'], actual['reason']), (case['status'], case['reason']), 'wrong combined refusal')
                require(not {'facts','dependencies','descriptor'}.intersection(actual), 'failure leaked facts')
            if case['id'] == 'C01':
                same((directory / 'inner-status.txt').read_text(), '65', 'not actual final Core65')
                diagnostic = ((directory / 'inner-stdout.bin').read_text() +
                              (directory / 'inner-stderr.bin').read_text())
                require(all(word in diagnostic for word in case['diagnostic_contains']), 'not intended body-slot rejection')
                same(provider.read_bytes(), invalid_bytes, 'actual provider did not change')
            elif case['id'] == 'C04':
                same(blob(offered.read_bytes()), blob(damaged), 'offered artifact changed')
                offered.unlink()  # exact patch plus approved original reconstructs offered bytes
            elif case['id'] == 'C07':
                same(marker.read_bytes(), b'selected-entry-observed\n', 'walk exhausted before selected entry')
            same(source.read_bytes(), source_bytes, 'Source changed unexpectedly')
            if case['id'] != 'C01': same(provider.read_bytes(), provider_bytes, 'provider changed unexpectedly')
            report['cases'].append(dict(id=case['id'], group=case['group'], baseline='passed', offered='passed',
                                        installation=actual_metadata['installation']))
            guard(); save()
        same((len(report['cases']), len(report['actors'])), (7,15), 'incomplete seven-cause inventory')
        report['status'] = 'passed-seven-combined-captured-bridge-causes'; save()
    except BaseException as error:
        report.update(status='failed', first_failure=dict(type=type(error).__name__, message=str(error))); save(); raise


if __name__ == '__main__': main()
