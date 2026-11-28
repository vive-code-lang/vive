# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Qualify fixed repairs, then optionally compare two payload-only prompt contexts."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from check import HERE, MODEL, ROOT, cohort, digest, grade, native_frontend, preview
from surface.tools import edit, typed_draft

SYSTEM = ('You are repairing a program in Vive Surface. No tools are available. '
          'Output exactly the selected return expression payload, without the return keyword, '
          'terminating semicolon, braces, code fence, explanation or report of testing. '
          'The editor splices it into the specified site; do not reproduce the body.')
PACKET = HERE / 'payload-cases.json'
ARITHMETIC_PACKET = HERE / 'arithmetic-cases.json'


def submit(path, case, revision, payload):
    before = path.read_bytes()
    try:
        result = typed_draft.splice(path, case['entry'], case['line'], case['column'], payload,
                                    expected=revision)
    except (edit.EditError, native_frontend.Diagnostic) as error:
        assert path.read_bytes() == before
        return dict(result=error.code, diagnostic=str(error))
    assert result['body'] == case['prefix'] + payload + case['suffix'], (case['id'], result)
    assert path.read_bytes() == before
    return grade(path, case, revision, result['body'])


def example_check(directory, text):
    path = directory / 'conversion-example.vive'
    path.write_text(text, encoding='utf-8')
    for n in range(-2, 5):
        want = dict(status='ok', value=n) if 0 <= n <= 3 else dict(status='trap')
        result = native_frontend.request('run', path=str(path), entry='convert', inputs=[n])
        assert result['observation'] == want, (n, result)
    return 7


def arithmetic_check(directory, source):
    path = directory / 'arithmetic-example.vive'
    path.write_text(source, encoding='utf-8')
    rows = [
        ('rise', -6, -5), ('rise', 5, 6), ('rise', 6, None),
        ('roundtrip', -6, -6), ('roundtrip', 4, 4), ('roundtrip', 5, None),
        # Wide words use canonical decimal strings, not unsafe JSON numbers.
        ('cycle', 0, 2), ('cycle', '18446744073709551614', 0),
        ('cycle', '18446744073709551615', 1),
        ('cycle', 2, 4),
        ('no_cycle', 0, 2), ('no_cycle', '18446744073709551615', None),
    ]
    for entry, n, expected in rows:
        want = dict(status='trap') if expected is None else dict(status='ok', value=expected)
        result = native_frontend.request('run', path=str(path), entry=entry, inputs=[n])
        assert result['observation'] == want, (entry, n, result)
    return len(rows)


def qualify(packet, directory):
    example_rows = example_check(directory, packet['conversion_example'])
    arithmetic_source = packet.get('arithmetic_example')
    arithmetic_rows = arithmetic_check(directory, arithmetic_source) if arithmetic_source is not None else None
    accepted = rejected = observations = 0
    for case in packet['trial']:
        path = directory / (case['id'] + '.vive')
        source = case['source'].encode('utf-8')
        path.write_bytes(source)
        revision = edit.inspect(path, case['entry'])['revision']
        p = preview(case, path, revision)
        assert p['obligation'] == dict(kind='fill-scalar-return', nominal=case['type'], bounds=case['bounds'])
        assert p['focus']['original'] == case['payload'], (case['id'], p)
        for payload, want in case['controls']:
            path.write_bytes(source)
            verdict = submit(path, case, revision, payload)
            assert verdict['result'] == want, (case['id'], payload, verdict, want)
            if want == 'accepted':
                accepted += 1
                observations += verdict['observations']
            else:
                rejected += 1
    summary = dict(pairs=len(packet['trial']), accepted_controls=accepted, rejected_controls=rejected,
                   observations=observations, conversion_example_observations=example_rows)
    if arithmetic_rows is not None:
        summary['arithmetic_example_observations'] = arithmetic_rows
    return summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--claude', help='explicitly run the balanced paid model comparison')
    parser.add_argument('--arithmetic', action='store_true', help='compare diagnostics with an executed example')
    parser.add_argument('--surface-compiler', type=Path, help='override the exact Surface executable')
    parser.add_argument('--report', type=Path, required=True)
    options = parser.parse_args()
    if not __debug__ or options.report.exists():
        parser.error('enable assertions and choose a new report path')
    if options.surface_compiler:
        native_frontend.BINARY = options.surface_compiler.resolve(strict=True)
    cli = shutil.which(options.claude) if options.claude else None
    if options.claude and not cli:
        parser.error('Claude executable not found')
    if cli:
        cli = str(Path(cli).absolute())
    packet_path = ARITHMETIC_PACKET if options.arithmetic else PACKET
    packet = json.loads(packet_path.read_bytes())
    arithmetic_source = packet.get('arithmetic_example') if options.arithmetic else None
    if options.arithmetic and not (isinstance(arithmetic_source, str) and arithmetic_source.strip()):
        parser.error('arithmetic comparison requires a nonempty checked example')
    revision = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
    version = subprocess.check_output([cli, '--version'], text=True, timeout=10).strip() if cli else None
    with options.report.open('x', encoding='utf-8') as log, tempfile.TemporaryDirectory(prefix='vive-payloads-') as temp:
        def record(event, **row):
            log.write(json.dumps(dict(event=event, **row), ensure_ascii=False) + '\n')
            log.flush()

        study = 'checked-arithmetic-example' if options.arithmetic else 'scalar-payload-only'
        record('start', study=study, source_revision=revision,
               packet_sha256=digest(packet_path), harness_sha256=digest(Path(__file__)),
               grader_sha256=digest(HERE / 'check.py'), preview_sha256=digest(Path(typed_draft.__file__)),
               frontend_executable_sha256=digest(native_frontend.BINARY), system=SYSTEM,
               model=MODEL if cli else None, cli_version=version)
        if options.arithmetic:
            record('comparison', arms=['diagnostics', 'arithmetic'],
                   order='diagnostics first on even packet indices, arithmetic first on odd indices')
        try:
            checked = qualify(packet, Path(temp))
            record('qualification', **checked)
            print('Payload-only controls:', json.dumps(checked, sort_keys=True), flush=True)
            if cli:
                cohort(packet['trial'], Path(temp), cli, record, system=SYSTEM, submit=submit,
                       language_example=packet['conversion_example'],
                       arithmetic_example=arithmetic_source)
        except Exception as error:
            record('harness-error', error_type=type(error).__name__, message=str(error))
            raise
        record('complete')


if __name__ == '__main__':
    main()
