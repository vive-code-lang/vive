"""Actual full bridge framing overflow from a long valid Source path, no limit override."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
sys.dont_write_bytecode = True
from installation import HERE, FREEZE, capture, git, blob, write, require
from check import ROOT, same, selection, verify_facts
from integrity import expected_dependencies, verify_dependencies


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('artifact', 'build-record', 'output'): parser.add_argument('--' + name, type=Path, required=True)
    parser.add_argument('--source-revision', required=True)
    args = parser.parse_args(); out = args.output.absolute()
    require(Path(__file__).resolve() == ROOT / HERE / 'framing.py', 'run the maintained committed receiver')
    require(out.resolve() == out and not out.exists(), 'use a new canonical output directory'); out.mkdir(mode=0o700)
    def guard():
        same(git(ROOT, 'rev-parse', 'HEAD').decode().strip(), args.source_revision, 'HEAD changed')
        same(git(ROOT, 'status', '--porcelain', '--', HERE, 'surface/tools/'), b'', 'dirty guarded source')
    guard(); installed, metadata = capture(ROOT, args.source_revision, out)
    bridge = json.loads(git(ROOT, 'show', FREEZE + ':' + HERE + 'oracle.json'))
    row = bridge['source_oracle']; raw = git(ROOT, 'show', row['git'] + ':' + row['path'])
    require(blob(raw) == row['blob'], 'wrong frozen oracle'); oracle = json.loads(raw)
    provider = (ROOT / bridge['providers']['ordinary']).resolve(strict=True)
    same(provider.read_bytes(), git(ROOT, 'show', args.source_revision + ':' + bridge['providers']['ordinary']), 'provider changed')
    artifact, record = args.artifact.resolve(strict=True), args.build_record.resolve(strict=True)
    approval = bridge['providers']['artifact']
    require(blob(artifact.read_bytes()) == approval['blob'] and artifact.stat().st_size == approval['bytes']
            and blob(record.read_bytes()) == approval['record_blob'], 'wrong native inputs')
    state = next(row for row in bridge['source_oracle']['expected_states'] if row['id'] == 'A04')
    report = dict(status='running', source_revision=args.source_revision, actors=[],
        classification='actual outer complete-reply framing exhaustion; no requested max_reply_utf8_bytes',
        limits='No independent inner-process observation or global worker deadline; no public basis or client execution.')
    def save(): write(out / 'report.json', report)
    save()
    try:
        for long in (False, True):
            guard(); directory = out / ('long-path' if long else 'baseline'); directory.mkdir()
            source_dir = directory
            if long:
                for index in range(9):
                    source_dir /= 'segment' + str(index) + 'x' * 140; source_dir.mkdir()
            source = source_dir / 'client.vive'; source.write_text('\n'.join(oracle['fixtures']['client.vive']) + '\n')
            request = dict(schema='internal-captured-bridge-request/1', source=str(source), provider=str(provider),
                artifact=str(artifact), build_record=str(record), selection=selection(oracle, 'shadow-continue'))
            write(directory / 'request.json', request)
            command = [sys.executable, '-I', '-S', '-B', *(['-O'] if sys.flags.optimize else []),
                str(installed / 'captured_loader.py'), str(installed / 'profile.json'), str(installed / 'bundle.json'), str(directory / 'request.json')]
            actor = dict(argv=command, cwd=str(ROOT), environment=dict(LC_ALL='C', TZ='UTC'),
                source_path_utf8_bytes=len(str(source).encode()), outcome='attempted')
            report['actors'].append(actor); write(directory / 'process.json', actor); save()
            process = subprocess.run(command, cwd=ROOT, env=actor['environment'], capture_output=True, timeout=600)
            (directory / 'stdout.bin').write_bytes(process.stdout); (directory / 'stderr.bin').write_bytes(process.stderr)
            actor.update(returncode=process.returncode, stdout_bytes=len(process.stdout), outcome='completed')
            write(directory / 'process.json', actor); save()
            require(not process.stderr and process.stdout.count(b'\n') == 1 and process.stdout.endswith(b'\n')
                    and len(process.stdout) <= 16384, 'wrong complete frame')
            reply = json.loads(process.stdout)
            if long:
                same((process.returncode, reply), (2, dict(status='unavailable', reason='reply-budget')), 'overflow exposed partial result')
                same(len(process.stdout), 52, 'changed refusal frame')
            else:
                same((process.returncode, reply['status'], reply['configured_members']), (0, 'ok', 38), 'baseline admission failed')
                result = reply['result']; same(result['status'], 'collected-internal-captured-bridge', 'baseline did not collect')
                require(result['public_basis'] is False and result['core_admission'] == 'not-run', 'baseline authority changed')
                verify_facts(result['facts'], state, oracle, source)
                verify_dependencies(result['dependencies'], expected_dependencies(request, metadata,
                    json.loads((installed / 'bundle.json').read_text())))
            guard(); actor['validated'] = True; save()
        report['status'] = 'passed-actual-full-bridge-framing'; save()
    except BaseException as error:
        report.update(status='failed', first_failure=dict(type=type(error).__name__, message=str(error))); save(); raise


if __name__ == '__main__': main()
