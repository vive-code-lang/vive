"""Replay the downloaded captured installation with fresh actual provider requests."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
sys.dont_write_bytecode = True
from installation import HERE, capture, git, write, require
from check import ROOT, same, scenarios, verify_facts
from integrity import expected_dependencies, verify_dependencies, corruption_controls


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('evidence', 'artifact', 'build-record', 'output'): parser.add_argument('--' + name, type=Path, required=True)
    args = parser.parse_args(); evidence = args.evidence.resolve(strict=True); out = args.output.absolute()
    require(out.resolve() == out and not out.exists(), 'use a new canonical output directory'); out.mkdir(mode=0o700)
    revision = git(ROOT, 'rev-parse', 'HEAD')
    def guard():
        same(git(ROOT, 'rev-parse', 'HEAD'), revision, 'HEAD changed')
        same(git(ROOT, 'status', '--porcelain', '--', HERE, 'surface/tools/'), b'', 'dirty reader source')
    guard(); metadata = json.loads((evidence / 'installation/manifest.json').read_text())
    expected = out / 'expected'; expected.mkdir(); expected_installation, expected_metadata = capture(ROOT, metadata['producing_revision'], expected)
    same(metadata, expected_metadata, 'restored installation manifest differs from producing Git objects')
    installed = evidence / 'installation'
    for path in expected_installation.iterdir(): same((installed / path.name).read_bytes(), path.read_bytes(), 'restored capture differs: ' + path.name)
    bundle = json.loads((installed / 'bundle.json').read_text())
    bridge = json.loads((evidence / 'bridge-oracle.json').read_text()); oracle = json.loads((evidence / 'source-oracle.json').read_text())
    reference = bridge['source_oracle']
    same((evidence / 'source-oracle.json').read_bytes(), git(ROOT, 'show', reference['git'] + ':' + reference['path']), 'restored literal oracle differs')
    same((evidence / 'bridge-oracle.json').read_bytes(), git(ROOT, 'show', 'aee3e3790d26a8841af0f2dcc642bf3a7185057e:' + HERE + 'oracle.json'), 'restored bridge oracle differs')
    providers = {}
    for kind in ('ordinary', 'retained'):
        raw = (evidence / (kind + '.vive')).read_bytes()
        same(raw, git(ROOT, 'show', metadata['producing_revision'] + ':' + bridge['providers'][kind]), 'restored provider differs')
        target = out / (kind + '.vive'); target.write_bytes(raw); providers[kind] = target
    artifact, record = args.artifact.resolve(strict=True), args.build_record.resolve(strict=True)
    report = dict(status='running', producing_revision=metadata['producing_revision'], reader_revision=revision.decode().strip(),
        restored_installation=metadata['installation'], actors=[], limits='Restored captured bytes execute; native input reused from separately verified sealed-query asset. No independent inner process observer.')
    def save(): write(out / 'report.json', report)
    save(); positives = {}
    try:
        for label, kind, lines, selected, extra, expected_result in scenarios(oracle, bridge):
            guard(); directory = out / label; directory.mkdir(); source = directory / 'client.vive'
            source.write_text('\n'.join(lines) + '\n')
            request = dict(schema='internal-captured-bridge-request/1', source=str(source), provider=str(providers[kind]),
                artifact=str(artifact), build_record=str(record), selection=selected, **extra)
            write(directory / 'request.json', request)
            argv = [sys.executable, '-I', '-S', '-B', *(['-O'] if sys.flags.optimize else []), str(installed / 'captured_loader.py'),
                str(installed / 'profile.json'), str(installed / 'bundle.json'), str(directory / 'request.json')]
            actor = dict(label=label, argv=argv, cwd=str(ROOT), environment=dict(LC_ALL='C', TZ='UTC'), outcome='attempted')
            report['actors'].append(actor); write(directory / 'process.json', actor); save()
            process = subprocess.run(argv, cwd=ROOT, env=actor['environment'], capture_output=True, timeout=600)
            (directory / 'stdout.bin').write_bytes(process.stdout); (directory / 'stderr.bin').write_bytes(process.stderr)
            actor.update(returncode=process.returncode, outcome='completed'); write(directory / 'process.json', actor); save()
            require(process.returncode == 0 and not process.stderr and process.stdout.count(b'\n') == 1
                    and process.stdout.endswith(b'\n') and len(process.stdout) <= 16384, 'restored process/frame failed')
            reply = json.loads(process.stdout); same((reply['status'], reply['installation'], reply['configured_members']), ('ok', metadata['installation'], 38), 'wrong restored installation')
            same(reply['runtime']['optimize'], sys.flags.optimize, 'wrong restored mode')
            result = reply['result']; same(result['core_admission'], 'not-run', 'restored query admitted client')
            if expected_result[0] == 'ok':
                same(result['status'], 'collected-internal-captured-bridge', 'restored bridge failed')
                require(result['public_basis'] is False and 'custody_basis' not in result, 'restored public authority')
                verify_facts(result['facts'], expected_result[1], oracle, source)
                expected_dep = expected_dependencies(request, metadata, bundle, retained=kind == 'retained')
                verify_dependencies(result['dependencies'], expected_dep)
                if kind == 'ordinary': positives[expected_result[1]['id']] = dict(facts=result['facts'], source=source,
                    dependencies=result['dependencies'], expected_dependencies=expected_dep)
            else:
                require(not {'facts', 'dependencies', 'descriptor'}.intersection(result), 'restored partial facts')
                if expected_result[0] == 'source': same((result['status'], result['diagnostic']['code']), ('source-rejected', expected_result[1]), 'restored Source refusal differs')
                else: same((result['status'], result['reason']), expected_result, 'restored unavailable differs')
            actor['validated'] = True; guard(); save()
        report['receiver_corruptions_detected'] = corruption_controls(positives, oracle,
            {state['id']: state for state in bridge['source_oracle']['expected_states']}, verify_facts)
        require(len(report['actors']) == 45, 'restored cohort incomplete')
        report.update(status='passed-restored-real-captured-bridge', positive_requests=22, checked_queries_reported=44); save()
    except BaseException as error:
        report.update(status='failed', first_failure=dict(type=type(error).__name__, message=str(error))); save(); raise


if __name__ == '__main__': main()
