"""Regenerate the original baseline units and entries against retained Core declarations."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

LEXICAL = Path('surface/tests/operations/whole_read/lexical')
STAGED = Path('surface/tests/operations/whole_read/staged')
PEER = Path('core/bench/resource/read-continuations')
PROVIDER = Path('core/bench/resource/owned-read/protocol.vive')
IMPORTS = 'import provider.vive\nimport client.vive\n'
OLD_ENTRY = '  set word 0\n  call finish_read slot both target ack word kind payload identity receipt else bad_slot'


RECEIPTS = {'wrapped': 'b0d395dbe2de5a506c8708cea849854bedb9d1fb',
            'direct': '64e582fd53e5c1116a3351fd643f88c2cec26aef',
            'staged': '391d3bbb79ad6dd7c9f72b72385f7923257f9b8b'}


def original_report(tree, revision, path):
    report = json.loads(subprocess.check_output(['git', '-C', tree, 'show', revision + ':' + path]))
    if 'source_map' in report and 'base_report' in report:
        base = original_report(tree, revision, report['base_report'])
        base['source_kind'] = report['source_kind']
        base['source_maps'] = {name: report['source_map'] for name in report['map_profiles']}
        return base
    return report


def reports(tree, edition):
    family = {'direct': 'operation-lexical-direct', 'wrapped': 'operation-lexical-d59-replay',
              'staged': 'operation-stages-reconciled'}[edition]
    revision = RECEIPTS[edition]
    record = original_report(tree, revision, f'docs/research/results/{family}.json')
    roles = ('staged-core', 'staged-units') if edition == 'staged' else ('selector', 'explicit', 'core')
    results = {}
    for row in record['profiles']:
        role = row['profile']
        if role not in roles:
            continue
        base = original_report(tree, revision, row['base_report'])
        if edition == 'direct':
            for key in row['remove_top_level']:
                del base[key]
            base.update(row['replace_top_level'])
            replacements = {c['label']: c for c in row['replace_commands']}
            base['commands'] = [replacements.get(c['label'], c) for c in base['commands']
                                if c['label'] not in row['remove_commands']]
        else:
            base['source_revision'] = base['core_tools_built_from'] = record['source_and_tools']
        results[role] = base
    return results


def query(report, label):
    return json.loads(next(c['stdout'] for c in report['commands'] if c['label'] == label))


def lexical(source, directory, report, role, direct):
    from surface.compiler.core_calls import CoreLibrary
    from surface.compiler.operation_lexical_source import probe

    baseline = directory / 'baseline'
    baseline.mkdir()
    entry = (source / PEER / 'entry.vive.in').read_text()
    control = (source / (LEXICAL / 'direct/finish.vive' if direct else PEER / 'finish.vive.in')).read_text()
    hand = directory / 'hand-core'
    hand.mkdir()
    (hand / 'client.vive').write_text('import provider.vive\n' + control)
    if role == 'core':
        fixed = '  call finish_read slot both target ack kind payload identity receipt else bad_slot'
        (baseline / 'entry.vive').write_text(IMPORTS + entry.replace(OLD_ENTRY, fixed))
        return
    provider = baseline / 'provider.vive'
    provider.write_text((source / PROVIDER).read_text() + (source / PEER / 'fixture.vive.in').read_text())
    candidate = 'selector' if role == 'selector' else 'explicit-exits'
    body = (source / LEXICAL / 'source' / (candidate + '.vive')).read_text()
    (baseline / 'candidate.vive').write_text(body)
    checked = probe(body, CoreLibrary(provider, query(report, 'baseline-query'), output_directory=baseline),
                    source_name='candidate.vive')
    emitted, mapping = checked.emit()
    assert checked.contract() == report['contracts']['baseline']
    assert mapping == report['source_maps']['baseline']
    if direct:
        call = '  call surface_finish slot both target ack identity kind payload receipt else bad_slot'
        (baseline / 'client.vive').write_text(emitted)
        (baseline / 'entry.vive').write_text(emitted + '\n' + entry.replace(OLD_ENTRY, call))
    else:
        wrapper = (source / LEXICAL / 'wrapper.vive.inc').read_text().replace(
            'call surface_finish_read slot both target ack kind payload identity receipt',
            'call surface_finish slot both target ack identity kind payload receipt')
        (baseline / 'client.vive').write_text(emitted + '\n' + wrapper)
        (baseline / 'entry.vive').write_text(IMPORTS + entry)


def staged(source, directory, report, role):
    from surface.compiler.core_calls import CoreLibrary
    from surface.compiler.modules import load
    from surface.compiler.operation_units import emit_unit

    baseline = directory / 'baseline'
    baseline.mkdir()
    client = (source / STAGED / 'client.vive').read_text()
    if role == 'staged-core':
        (baseline / 'client.vive').write_text(client)
        return
    provider = baseline / 'protocol.vive'
    provider.write_text((source / PROVIDER).read_text())
    library = CoreLibrary(provider, query(report, 'baseline-public-provider'), output_directory=baseline)
    calls = (('target', 'target_first slot both notice 0 data late', 'surface_finish_target slot both notice data late'),
             ('ack', 'late_ack slot late notice done', 'surface_finish_ack slot late notice done'),
             ('recycle', 'recycle slot done next', 'surface_finish_recycle slot done next'))
    bodies = []
    for stage, old, new in calls:
        path = baseline / (stage + '.surface.vive')
        path.write_bytes((source / STAGED / (stage + '.vive')).read_bytes())
        unit, _ = emit_unit(load(path, library=library), 'finish_' + stage)
        (baseline / (stage + '.unit.vive')).write_text(unit)
        bodies.append('\n'.join(line for line in unit.splitlines() if not line.startswith('import ')))
        client = client.replace('call ' + old, 'call ' + new)
    (baseline / 'client.vive').write_text(client + ''.join('\n' + body + '\n' for body in bodies))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('edition', choices=('direct', 'wrapped', 'staged'))
    parser.add_argument('source', type=Path)
    parser.add_argument('study', type=Path)
    parser.add_argument('directory', type=Path)
    args = parser.parse_args()
    sys.path.insert(0, str(args.source))
    for role, report in reports(args.study, args.edition).items():
        directory = args.directory / role
        directory.mkdir(parents=True)
        (directory / 'report.json').write_text(json.dumps(report) + '\n')
        if args.edition == 'staged':
            staged(args.source, directory, report, role)
        else:
            lexical(args.source, directory, report, role, args.edition == 'direct')


if __name__ == '__main__':
    main()
