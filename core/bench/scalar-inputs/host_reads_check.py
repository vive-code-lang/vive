#!/usr/bin/env python3
"""Focused host-scalar admission and Reference checks; no native compilation.

The observer receives inputs only. Expected outcomes are frozen literal data.
The caller supplies actual built tool provenance; this runner never builds it.
"""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys

CORE = Path(__file__).resolve().parents[2]
ROOT = CORE.parent
HERE = Path(__file__).resolve().parent / 'host-reads'
FREEZE = '38377c6f28599606b15a024901defc05e605b394'
SETUP = '99f4a54021b4b426cc67c3478bc9d8503e119e0d'
SOURCES = {'provider.vive': SETUP, 'positive.vive': SETUP, 'cases.json': FREEZE}
GUARDED = ('core',)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def decode(text):
    def pairs(items):
        result = {}
        for key, value in items:
            require(key not in result, 'duplicate JSON key: ' + key)
            result[key] = value
        return result
    return json.loads(text, object_pairs_hook=pairs)


def same(actual, expected, message):
    require(json.dumps(actual, sort_keys=True) == json.dumps(expected, sort_keys=True), message)


def tape(plan):
    result = []
    for row in plan['reference']:
        bag = plan['host_inputs'][row['bag']]
        host = dict(kind='record', name='Bag', fields=[dict(kind='slice', items=[
            dict(kind='record', name='Row', fields=[dict(kind='word', value=item['value']), dict(kind='text', value=item['name'])])
            for item in bag['rows']])])
        result.append(dict(id=row['id'], procedure=row['entry'], inputs=[host, dict(kind='word', value=row['word'])]))
    return result


def expected(plan):
    return [dict(id=row['id'], **row['expected'], **plan['common_reference_observations'],
                 byte_regions=[list(item['name'].encode('utf-8')) for item in plan['host_inputs'][row['bag']]['rows']])
            for row in plan['reference']]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', required=True)
    parser.add_argument('--vive', type=Path, default=CORE / '.lake/build/bin/vive')
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--artifacts', type=Path, required=True)
    args = parser.parse_args()
    require(re.fullmatch('[0-9a-f]{40}', args.core_tools_built_from) is not None, 'supply the full actual tool-build revision')
    out = args.artifacts.resolve()
    require(out.is_relative_to(ROOT / '.local') and out != ROOT / '.local', 'use a fresh ignored .local artifact directory')
    out.mkdir(parents=True, exist_ok=False)
    report = dict(status='running', commands=[], guards=[], sources={}, observations=[],
                  scope='18 Reference literals,4 named admissions,8 writeback refusals; no native/compiler build/performance proof')
    env = {**os.environ, 'RUSTUP_AUTO_INSTALL': '0'}
    owned = {}

    def norm(text): return str(text).replace(str(out), '$RUN_ROOT').replace(str(ROOT), '$VIVE_ROOT')
    def save():
        temporary = out / 'report.tmp'
        temporary.write_text(norm(json.dumps(report, indent=2)) + '\n')
        temporary.replace(out / 'report.json')
    def command(label, argv, *, cwd=CORE, guard=False):
        row = dict(label=label, argv=[norm(arg) for arg in argv], cwd=norm(cwd))
        records = report['guards' if guard else 'commands']
        process = None
        try:
            process = subprocess.Popen(list(map(str, argv)), cwd=cwd, env=env, text=True,
                                       stdout=subprocess.PIPE, stderr=subprocess.PIPE, start_new_session=True)
            stdout, stderr = process.communicate(timeout=180)
        except BaseException as error:
            stdout, stderr = '', ''
            if process is not None:
                try: os.killpg(process.pid, signal.SIGKILL)
                except ProcessLookupError: pass
                stdout, stderr = process.communicate()
            row.update(outcome=type(error).__name__, stdout=norm(stdout), stderr=norm(stderr))
            records.append(row); save(); raise
        process = subprocess.CompletedProcess(list(map(str, argv)), process.returncode, stdout, stderr)
        row.update(returncode=process.returncode, stdout=norm(process.stdout), stderr=norm(process.stderr))
        records.append(row); save(); return process
    def git(*argv):
        process = command('git-' + str(len(report['guards'])), ['git', *argv], cwd=ROOT, guard=True)
        require(process.returncode == 0 and not process.stderr, 'source guard failed')
        return process.stdout
    def unchanged():
        same(git('rev-parse', 'HEAD').strip(), report['source_revision'], 'HEAD changed')
        same(git('status', '--porcelain', '--', *GUARDED), '', 'focused sources changed')
        for path, text in owned.items():
            require(path.is_file() and not path.is_symlink() and path.read_text() == text, 'input artifact changed: ' + str(path))
    def actor(label, argv, *, accepted=True, diagnostic=None):
        unchanged(); process = command(label, argv)
        if accepted:
            require(process.returncode == 0 and not process.stderr, label + ': ' + process.stderr)
        else:
            require(process.returncode == 1 and not process.stdout and all(part in process.stderr for part in diagnostic), 'wrong writeback refusal: ' + process.stderr)
        unchanged(); return process.stdout

    save()
    try:
        report['source_revision'] = git('rev-parse', 'HEAD').strip()
        report['core_tools_built_from'] = git('rev-parse', '--verify', args.core_tools_built_from + '^{commit}').strip()
        same(report['core_tools_built_from'], args.core_tools_built_from, 'tool revision changed')
        same(git('diff', args.core_tools_built_from, report['source_revision'], '--', 'core'), '', 'Core differs from actual tool build')
        same(git('check-ignore', out.relative_to(ROOT).as_posix()).strip(), out.relative_to(ROOT).as_posix(), 'artifacts must be ignored')
        for name, revision in SOURCES.items():
            path = HERE / name; text = path.read_text()
            same(git('show', revision + ':' + path.relative_to(ROOT).as_posix()), text, 'frozen fixture changed')
            report['sources'][name] = text
            target = out / name; target.write_text(text); owned[target] = text
        observer = HERE / 'Reference.lean'; report['sources']['Reference.lean'] = observer.read_text()
        plan = decode(report['sources']['cases.json']); inputs = tape(plan)
        require(len(inputs) == 18 and len({r['id'] for r in inputs}) == 18, 'wrong literal coverage')
        for row in plan['reference']:
            require(type(row['expected']['ok']) is bool and all(type(v) is int for v in row['expected']['words']), 'wrong literal types')
        input_path = out / 'inputs.json'; input_path.write_text(json.dumps(inputs) + '\n'); owned[input_path] = input_path.read_text()
        report['inputs'] = inputs
        lake = shutil.which(args.lake); require(lake is not None, 'Lake unavailable')
        vive = args.vive.resolve(); require(vive.is_file(), 'Core tool unavailable')
        actor('lean-version', [lake, 'env', 'lean', '--version'])
        require(actor('provider-admit', [vive, 'check', out / 'provider.vive']).startswith('checked '), 'provider not checked')
        require(actor('positive-admit', [vive, 'check', out / 'positive.vive']).startswith('checked '), 'positive caller not checked')
        raw = actor('reference', [lake, 'env', 'lean', '--run', observer, out / 'positive.vive', input_path])
        report['observations'] = decode(raw); same(report['observations'], expected(plan), 'frozen Reference outcome mismatch')
        controls = plan['writeback_controls']; directory = out / 'controls'; directory.mkdir()
        for helper in controls['helpers']:
            template = controls['source_template'].replace('$PROVIDER', f'"../provider.vive" (Bag, {helper})')
            rows = [dict(id='named', **controls['named_admission']), *controls['refusals']]
            for row in rows:
                source = template.replace('$HELPER', helper).replace('$ACTUALS', row['actuals'])
                path = directory / (helper + '-' + row['id'] + '.vive'); path.write_text(source); owned[path] = source
                if row['id'] == 'named':
                    require(actor(helper + '-named', [vive, 'check', path]).startswith('checked '), 'distinct named call not checked')
                else:
                    actor(helper + '-' + row['id'], [vive, 'check', path], accepted=False,
                          diagnostic=[row['diagnostic_prefix'], "'" + helper + row['diagnostic_suffix']])
        unchanged(); report.update(status='passed-focused-host-scalar-inputs', coverage=dict(commands=16, Reference=18, named_admissions=4, refusals=8, native=0))
        require(len(report['commands']) == 16, 'incomplete actor program'); save()
        print('PASS:18 Reference literals/4 named admissions/8 writeback refusals; no native run')
        return 0
    except BaseException as error:
        report.update(status='failed', error=type(error).__name__ + ': ' + str(error)); save()
        if isinstance(error, (KeyboardInterrupt, SystemExit)): raise
        print('FAIL:', error, file=sys.stderr); return 1


if __name__ == '__main__': raise SystemExit(main())
