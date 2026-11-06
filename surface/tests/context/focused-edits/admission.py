#!/usr/bin/env python3
"""Ordinary Source CLI admission preflight; no generated client/runtime authority."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import signal
import subprocess
import sys

ROOT = next(p for p in Path(__file__).resolve().parents if (p/'surface/vive').is_file())
PACKET = '6a7f3830568132c2a3f2b62048d32d1a43cfe4a6'
PLAN = '883c45a7edcd1c9130f96296528a78725d10c8a4'
HERE = 'surface/tests/context/focused-edits/'


def need(value, message):
    if not value:
        raise ValueError(message)


def blob(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()


def git(*args):
    return subprocess.check_output(['git', *args], cwd=ROOT, timeout=30)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source-revision', required=True)
    parser.add_argument('--build-report', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    out = args.output.absolute()
    need(out.resolve() == out and out.is_relative_to(ROOT/'.local') and not out.exists(), 'fresh owned local output required')
    out.mkdir(mode=0o700)
    report = dict(status='running', source_revision=args.source_revision, actors=[], inputs=[], first_failure=None,
                  limits='Ordinary CLI admission only; imports/pyc are not a captured source seal. Provider queries include nested Lake build work. No generated client admission, editor application, runtime or cost qualification.')
    watched = {}
    build = json.loads(args.build_report.read_bytes())
    tools = build['tool_artifacts']
    env = dict(PATH=str(ROOT/'.local/spec-tools/lean-4.19.0-linux/bin')+':/usr/bin:/bin',
               LANG='C.UTF-8', LC_ALL='C.UTF-8', TZ='UTC')
    report['environment'] = env
    def save():
        (out/'report.json').write_text(json.dumps(report, indent=2)+'\n')
    def retain(path, raw):
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
        watched[path] = raw
        report['inputs'].append(dict(path=str(path), blob=blob(raw), bytes=len(raw)))
    def guard(binary=False):
        need(git('rev-parse', 'HEAD').decode().strip() == args.source_revision, 'HEAD changed')
        need(not git('status', '--porcelain', '--untracked-files=normal'), 'dirty source')
        need(git('rev-parse', 'HEAD:core').decode().strip() == build['core_tree'], 'Core differs from observed build')
        for path, raw in watched.items():
            need(path.is_file() and not path.is_symlink() and path.read_bytes() == raw, 'retained input changed')
        for row in tools:
            path = Path(row['path']); info = path.stat()
            need(not path.is_symlink() and [info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns,
                 info.st_ctime_ns, info.st_mode] == row['identity'], 'tool identity changed')
            if binary:
                need(blob(path.read_bytes()) == row['blob'], 'tool bytes differ from build')
    def replace(lines, edits):
        lines = list(lines)
        for edit in edits:
            need(lines[edit['line']-1] == edit['old'], 'wrong numbered source line')
            lines[edit['line']-1] = edit['new']
        return lines
    save()
    try:
        need(build['status'] == 'passed' and build['exit_code'] == 0, 'build did not pass')
        need(Path(__file__).resolve() == ROOT/HERE/'admission.py', 'commit public producer before execution')
        guard(binary=True)
        retain(out/'admission.py', git('show', args.source_revision+':'+HERE+'admission.py'))
        retain(out/'build.json', args.build_report.read_bytes())
        packet_raw = git('show', PACKET+':'+HERE+'cases.json'); packet = json.loads(packet_raw)
        plan_raw = git('show', PLAN+':'+HERE+'runtime-plan.json'); plan = json.loads(plan_raw)
        need(plan['Source_packet_revision'] == PACKET, 'plan selects another Source packet')
        retain(out/'cases.json', packet_raw); retain(out/'runtime-plan.json', plan_raw)
        seed = packet['seed']; raw = git('show', seed['git']+':'+seed['path'])
        need(blob(raw) == seed['blob'], 'wrong original Source oracle')
        retain(out/'source-oracle.json', raw); literal = json.loads(raw)['fixtures']['client.vive']
        provider = packet['provider']; raw = git('show', provider['git']+':'+provider['path'])
        need(blob(raw) == provider['blob'], 'wrong typed Reader provider')
        retain(out/'provider.vive', raw)
        expected = {(u['case'], u['edition']): u for u in plan['Source_units']}
        units = []
        for case in packet['cases']:
            before = replace(literal, case['prepare'])
            for edition, lines in [('before', before), ('after', replace(before, case['after']))]:
                raw = ('\n'.join(lines)+'\n').encode(); item = expected[(case['id'], edition)]
                need([len(lines), len(raw), blob(raw)] == [item['lines'], item['bytes'], item['blob']], 'frozen Source materialization differs')
                path = out/item['path']; retain(path, raw); units.append((case['id']+'-'+edition, path, None))
            if 'bad' in case:
                raw = ('\n'.join(replace(before, [case['bad']]))+'\n').encode()
                path = out/'bad'/case['id']/'client.vive'; retain(path, raw)
                units.append((case['id']+'-bad', path, case['bad']['expect_code']))
        need(len(expected) == 12 and len(units) == 15, 'changed admission inventory')
        report['plan'] = [u[0] for u in units]; guard(binary=True); save()
        for label, path, code in units:
            guard()
            flags = ['-O'] if sys.flags.optimize else []
            argv = [sys.executable, *flags, '-B', str(ROOT/'surface/vive'), 'check', str(path),
                    '--core-library', str(out/'provider.vive'), '--core-query', 'compiled',
                    '--lake', str(ROOT/'.local/spec-tools/lean-4.19.0-linux/bin/lake')]
            row = dict(label=label, argv=argv, cwd=str(ROOT), outcome='attempted', expected_code=code)
            report['actors'].append(row); save()
            with subprocess.Popen(argv, cwd=ROOT, env=env, stdin=subprocess.DEVNULL,
                                  stdout=subprocess.PIPE, stderr=subprocess.PIPE, start_new_session=True) as child:
                try:
                    stdout, stderr = child.communicate(timeout=120)
                except BaseException:
                    try: os.killpg(child.pid, signal.SIGKILL)
                    except ProcessLookupError: pass
                    stdout, stderr = child.communicate()
                    retain(out/'actors'/label/'stdout', stdout); retain(out/'actors'/label/'stderr', stderr)
                    row.update(outcome='interrupted-or-timeout', returncode=child.returncode); save(); raise
            retain(out/'actors'/label/'stdout', stdout); retain(out/'actors'/label/'stderr', stderr)
            row.update(outcome='completed', returncode=child.returncode); save(); guard()
            if code is None:
                need(child.returncode == 0 and stderr == b'', 'valid Source refused')
                value = json.loads(stdout)
                need(value['status'] == 'checked' and value['core_admission'] == 'not-run', 'unexpected Source check response')
            else:
                need(child.returncode == 2 and stdout == b'', 'invalid Source not rejected')
                value = json.loads(stderr)
                need(value['status'] == 'rejected' and value['diagnostic']['code'] == code, 'wrong Source refusal category')
            row['qualified'] = True; save()
        guard(binary=True); report.update(status='passed-12-valid-3-refused', runtime='not-run'); save()
    except BaseException as error:
        report.update(status='failed', first_failure=dict(type=type(error).__name__, message=str(error)))
        save(); raise
    print(report['status'])


if __name__ == '__main__':
    main()
