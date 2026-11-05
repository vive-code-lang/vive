#!/usr/bin/env python3
"""Count frozen ablation source only after complete receipt qualification."""
from copy import deepcopy
from fractions import Fraction
from functools import lru_cache
import argparse
import gzip
from importlib import import_module, metadata
import json
import math
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[6]
BASE = 'surface/tests/host-ordering/algorithm/'
HERE = BASE + 'ablation/accounting/'
MANIFEST = HERE + 'manifest.json'
REVIEW = HERE + 'qualification-review.json'
MANIFEST_PIN = '01ee8122fcb7c94ddbfb14a5ab9b9c2a8f1d8444'
REVIEW_PIN = '5f32234f5b2b0a480850f1b6ae729714b1239114'
CONTROL_VALIDATOR = BASE + 'ablation/controlled_evidence.py'
CONTROL_RUNNER = BASE + 'ablation/run_controlled.py'
MODULES = {
    BASE + 'ablation/main_evidence.py': 'surface.tests.host-ordering.algorithm.ablation.main_evidence',
    CONTROL_VALIDATOR: 'surface.tests.host-ordering.algorithm.ablation.controlled_evidence',
    BASE + 'comparison_evidence.py': 'surface.tests.host-ordering.algorithm.comparison_evidence',
}
ENCODINGS = ('cl100k_base', 'o200k_base')
ARMS = ('A0', 'A1', 'A0M', 'A1M', 'A2', 'A3')
OWNED = ROOT / '.local/object-model-research/ablation-accounting'
HEX = re.compile(r'[0-9a-f]{40}\Z')


def require(ok, message):
    if not ok:
        raise ValueError(message)


def decode(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            require(key not in result, 'duplicate JSON field: ' + key)
            result[key] = value
        return result
    def invalid(value):
        raise ValueError('nonfinite JSON number: ' + value)
    def finite(value):
        parsed = float(value)
        require(math.isfinite(parsed), 'nonfinite JSON number: ' + value)
        return parsed
    return json.loads(raw, object_pairs_hook=pairs, parse_constant=invalid, parse_float=finite)


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), allow_nan=False)


def same(actual, expected, message):
    if isinstance(actual, bytes) or isinstance(expected, bytes):
        require(type(actual) is bytes and type(expected) is bytes and actual == expected, message)
    else:
        require(canonical(actual) == canonical(expected), message)


def immutable(value):
    require(type(value) is str and HEX.fullmatch(value) is not None, 'nonimmutable Git revision/blob')
    return value


def relative(value):
    require(type(value) is str and bool(value), 'empty repository path')
    path = PurePosixPath(value)
    require(not path.is_absolute() and path.as_posix() == value and '..' not in path.parts
            and '\x00' not in value and ':' not in value, 'invalid repository path')
    return value


def git(*arguments):
    result = subprocess.run(['git', *arguments], cwd=ROOT, capture_output=True, timeout=30)
    require(result.returncode == 0 and not result.stderr, 'Git read failed')
    return result.stdout


@lru_cache(maxsize=64)
def frozen_file(revision, path):
    immutable(revision); relative(path)
    line = git('ls-tree', revision, '--', path).decode('utf-8')
    match = re.fullmatch(r'100644 blob ([0-9a-f]{40})\t' + re.escape(path) + r'\n', line)
    require(match is not None, 'input is not a regular 0644 Git blob: ' + path)
    return match[1], git('show', revision + ':' + path)


def read_regular(path):
    path = Path(path)
    require(not path.is_symlink() and stat.S_ISREG(path.lstat().st_mode), 'input is not regular')
    return path.read_bytes()


def read_receipt(path):
    return unpack_receipt(read_regular(path))


def unpack_receipt(raw):
    return decode(gzip.decompress(raw) if raw.startswith(b'\x1f\x8b') else raw)


def inputs():
    manifest = decode(frozen_file(MANIFEST_PIN, MANIFEST)[1])
    review = decode(frozen_file(REVIEW_PIN, REVIEW)[1])
    same(review['source_accounting_manifest'], dict(path=MANIFEST, revision=MANIFEST_PIN), 'wrong review manifest')
    require(list(manifest['files']) == ['L0', 'L1', 'L0M', 'L1M', 'L2', 'L3', 'Q0', 'Q1', 'W', 'W2', 'W3', 'K', 'P', 'H'], 'wrong fourteen-file inventory')
    same([row['id'] for row in manifest['arms']], list(ARMS), 'wrong arm order')
    require(manifest['tokenizer']['package'] == 'tiktoken' and manifest['tokenizer']['version'] == '0.12.0'
            and manifest['tokenizer']['encodings'] == list(ENCODINGS)
            and manifest['tokenizer']['method'] == 'encode_ordinary', 'wrong tokenizer contract')
    files = {}
    for name, row in manifest['files'].items():
        blob, raw = frozen_file(row['revision'], row['path'])
        same(blob, row['git_blob'], 'changed counted Git blob')
        require(row['git_mode'] == '100644' and row['encoding'] == 'UTF-8' and len(raw) == row['utf8_bytes'], 'changed file metadata')
        require(raw.decode('utf-8').encode('utf-8') == raw, 'nonroundtripping UTF-8')
        files[name] = raw
    require(files['W'] == files['W2'] == files['W3'] and files['Q0'] == files['Q1'] == b'module q;\n', 'wrong W/Q materialization')
    boundary = manifest['components']['K_primary']
    require(boundary['file'] == 'K' and boundary['byte_start'] == 0
            and boundary['byte_end_exclusive'] == files['K'].index(b'\nend\n') + 5, 'wrong diagnostic prefix')
    return dict(manifest=manifest, review=review, files=files)


def load_binding(spec):
    require(type(spec) is str and spec.count(':') == 1, 'use controlled binding REV:PATH')
    revision, path = spec.split(':', 1)
    blob, raw = frozen_file(revision, path)
    value = decode(raw)
    require(set(value) == {'format', 'source_revision', 'core_tools_built_from', 'validator', 'receipt'}
            and value['format'] == 'ablation-controlled-accounting-binding-1', 'wrong controlled binding schema')
    for key in ('source_revision', 'core_tools_built_from'):
        immutable(value[key])
    require(set(value['validator']) == {'path', 'revision', 'git_blob'} and value['validator']['path'] == CONTROL_VALIDATOR,
            'unapproved controlled validator')
    same(value['validator']['revision'], value['source_revision'], 'validator is not the executed source revision')
    require(set(value['receipt']) == {'path', 'git_blob'}, 'wrong controlled archive binding')
    receipt_blob, receipt_raw = frozen_file(revision, relative(value['receipt']['path']))
    same(receipt_blob, immutable(value['receipt']['git_blob']), 'wrong controlled archive blob')
    return dict(revision=revision, path=path, git_blob=blob, value=value, archived=unpack_receipt(receipt_raw))


def validate_binding(controlled, binding, main):
    value = binding['value']
    for key in ('source_revision', 'core_tools_built_from'):
        same(controlled[key], value[key], 'controlled source/build differs from reviewed binding')
    same(controlled, binding['archived'], 'supplied controlled raw receipt differs from frozen archive')
    same(value['validator']['path'], CONTROL_VALIDATOR, 'unapproved controlled validator')
    same(value['validator']['revision'], controlled['source_revision'], 'wrong controlled validator revision')
    same(controlled['source_objects'][CONTROL_VALIDATOR], value['validator']['git_blob'], 'wrong executed controlled validator object')
    same(sorted(controlled['source_objects']), sorted(set(main['source_objects']) | {CONTROL_VALIDATOR, CONTROL_RUNNER}),
         'controlled dependency inventory differs from the reviewed two-file extension')
    for path, blob in main['source_objects'].items():
        same(controlled['source_objects'][path], blob, 'controlled prerequisite object differs: ' + path)
    require(main['source_revision'] != '', 'missing Main36 prerequisite')


def _identity(report, label):
    rows = [row for row in report['commands'] if row['label'] == label]
    require(len(rows) == 1, 'missing/duplicate identity actor')
    row = rows[0]
    require(type(row.get('returncode')) is int and row['returncode'] == 0 and 'outcome' not in row,
            'failed identity actor')
    require(type(row.get('argv')) is list and all(type(arg) is str for arg in row['argv'])
            and all(type(row.get(key)) is str for key in ('cwd', 'stdout', 'stderr')), 'lost identity argv/streams')
    return {key: row[key] for key in ('argv', 'cwd', 'returncode', 'stdout', 'stderr')}


def compatibility(core, main, review):
    same(review, decode(frozen_file(REVIEW_PIN, REVIEW)[1]), 'changed fixed compatibility review')
    for name, report in (('before', core), ('after', main)):
        for key in ('source_revision', 'core_tools_built_from'):
            same(report[key], review[name][key], 'receipt differs from fixed review pins')
    common = set(core['source_objects']) & set(main['source_objects'])
    expected_changed = {row['path']: row for row in review['changed_shared_objects']}
    same(len(common), review['shared_dependency_count'], 'different shared dependency set')
    same(sorted(common), sorted(set(review['unchanged_shared_objects']) | set(expected_changed)), 'different shared dependency paths')
    for path in common:
        if path in expected_changed:
            same([core['source_objects'][path], main['source_objects'][path]],
                 [expected_changed[path]['before'], expected_changed[path]['after']], 'unreviewed changed object')
        else:
            same([core['source_objects'][path], main['source_objects'][path]],
                 [review['unchanged_shared_objects'][path]] * 2, 'unreviewed shared object')
    before, after = core['source_revision'], main['source_revision']
    paths = git('diff', '--name-only', before, after, '--', 'core').decode().splitlines()
    same(paths, [row['path'] for row in review['exact_Core_changes']], 'additional Core changes')
    for row in review['exact_Core_changes']:
        same([frozen_file(before, row['path'])[0], frozen_file(after, row['path'])[0]],
             [row['before'], row['after']], 'changed exact Core diff pair')
    for path, blob in review['K_P_H'].items():
        same([frozen_file(before, path)[0], frozen_file(after, path)[0]], [blob, blob], 'changed K/P/H')
    for label, expected in review['identities'].items():
        same(_identity(core, label), expected, 'historical tool identity differs')
        same(_identity(main, label), expected, 'Main36 tool identity differs')
    same(core['environment'], review['environment'], 'historical environment differs')
    same(main['environment'], review['environment'], 'Main36 environment differs')
    return dict(review_revision=REVIEW_PIN, shared_objects=len(common), changed_objects=len(expected_changed),
                Core_paths=paths, python_driver_identity='unknown in historical Core A; no equality asserted')


def _validator(spec, report, *, historical=False):
    path = spec['path']
    require(path in MODULES, 'validator module is not allowed')
    revision = immutable(spec['revision']); blob, raw = frozen_file(revision, path)
    same(blob, immutable(spec['git_blob']), 'validator object differs from reviewed pin')
    same(report['source_objects'][path], blob, 'validator differs from executed object')
    same(read_regular(ROOT / path), raw, 'current validator bytes differ from immutable object')
    require(git('status', '--porcelain', '--', path) == b'', 'dirty validator')
    skip = {BASE + 'run_controlled.py'} if historical else set()
    for leaf, expected in report['source_objects'].items():
        if leaf.endswith('.py') and leaf not in skip:
            same(frozen_file(report['source_revision'], leaf)[0], expected, 'wrong executed Python leaf object')
            same(read_regular(ROOT / leaf), frozen_file(report['source_revision'], leaf)[1], 'current imported helper differs: ' + leaf)
    for parent in ('surface', 'surface/tests', 'surface/tests/host-ordering', BASE.rstrip('/'),
                   BASE + 'ablation', 'surface/tests/cross_layer', 'surface/tools'):
        initializer = ROOT / parent / '__init__.py'
        require(not initializer.exists() and not initializer.is_symlink(), 'unreviewed Python package initializer')
    sys.path.insert(0, str(ROOT)) if str(ROOT) not in sys.path else None
    module = import_module(MODULES[path])
    same(str(Path(module.__file__).resolve()), str((ROOT / path).resolve()), 'validator imported from another path')
    return module


def qualify(main, controlled, core, binding, frozen):
    """All actual strict receiver checks finish before any counter is loaded."""
    manifest, review = frozen['manifest'], frozen['review']
    for key, report in (('main36', main), ('Core_A', core)):
        expected = manifest['behavior_prerequisites'][key]
        for name in ('source_revision', 'core_tools_built_from'):
            same(report[name], expected[name], 'unreviewed prerequisite pin')
        archive = review['after' if key == 'main36' else 'before']['receipt']
        same(report, unpack_receipt(frozen_file(REVIEW_PIN, archive)[1]), 'raw prerequisite differs from fixed archive')
    validate_binding(controlled, binding, main)
    modules = {}
    for name, spec, report in (
            ('main36', manifest['behavior_prerequisites']['main36']['validator'], main),
            ('controlled', binding['value']['validator'], controlled),
            ('Core_A', manifest['behavior_prerequisites']['Core_A']['validator'], core)):
        try:
            modules[name] = _validator(spec, report, historical=name == 'Core_A')
        except (ValueError, RuntimeError, KeyError, TypeError, OSError) as error:
            raise ValueError(name + ' immutable validator: ' + str(error)) from error
    summaries = {}
    for name, report in (('main36', main), ('controlled', controlled), ('Core_A', core)):
        try:
            module = modules[name]
            if name == 'main36': summaries[name] = module.validate_report(report, module.contracts())
            elif name == 'controlled': summaries[name] = module.validate_report(report, module.contracts(), main)
            else: summaries[name] = module.validate_report(report, *module.contracts())
        except (ValueError, RuntimeError, KeyError, TypeError, IndexError, AttributeError) as error:
            raise ValueError(name + ' strict prerequisite: ' + str(error)) from error
    # The controlled receiver also checks these; repeat the cross-receipt edge
    # here so a future validator cannot silently drop the prerequisite relation.
    for path, blob in main['source_objects'].items():
        same(controlled['source_objects'][path], blob, 'controlled dependency differs from fixed Main36')
    same(controlled['source_files'][:6], main['source_files'], 'controlled Source closures differ')
    same(controlled['tools'], main['tools'], 'controlled tool paths/target differ')
    same(controlled['environment'], main['environment'], 'controlled environment differs')
    for label in review['identities']:
        same(_identity(controlled, label), _identity(main, label), 'controlled identity actor differs')
    return dict(validators=deepcopy(summaries), compatibility=compatibility(core, main, review),
                controlled_binding={key: binding[key] for key in ('revision', 'path', 'git_blob')})


def load_counters():
    require(metadata.version('tiktoken') == '0.12.0', 'install/review pinned tiktoken separately')
    module = import_module('tiktoken')
    return {name: module.get_encoding(name) for name in ENCODINGS}


def _fraction(numerator, denominator):
    require(type(numerator) is int and type(denominator) is int and denominator > 0, 'invalid fraction')
    value = Fraction(numerator, denominator)
    return dict(numerator=numerator, denominator=denominator,
                reduced_numerator=value.numerator, reduced_denominator=value.denominator)


def count_sources(frozen, counters):
    """Pure arithmetic seam for fake-counter tests; CLI calls only after qualify."""
    require(list(counters) == list(ENCODINGS), 'wrong counter encoding set/order')
    expected = inputs()
    same(frozen['manifest'], expected['manifest'], 'changed counting manifest')
    require(frozen['files'] == expected['files'], 'counted source bytes/inventory changed')
    manifest = frozen['manifest']; raws = dict(frozen['files'])
    boundary = manifest['components']['K_primary']
    raws['K_primary'] = raws['K'][boundary['byte_start']:boundary['byte_end_exclusive']]
    counts = {}
    for name, raw in raws.items():
        text = raw.decode('utf-8')
        counts[name] = dict(utf8_bytes=len(raw), unicode_codepoints=len(text),
            lf_lines=raw.count(b'\n') + int(bool(raw) and not raw.endswith(b'\n')), final_lf=raw.endswith(b'\n'),
            tokens={encoding: len(counter.encode_ordinary(text)) for encoding, counter in counters.items()})
    def total(names):
        require(len(names) == len(set(names)) and all(name in counts for name in names), 'wrong counted-file list')
        return dict(files=list(names), tokens={encoding: sum(counts[name]['tokens'][encoding] for name in names) for encoding in ENCODINGS})
    scopes = {}
    for key, scope in manifest['scopes'].items():
        treatments = scope['treatments'] if 'treatments' in scope else dict(scope['source'], Core_A=scope['Core_A'])
        totals = {arm: total(names) for arm, names in treatments.items()}
        allow = key != 'actual_primary_loaded_closure'
        fractions = {arm: {encoding: dict(Core_over_Surface=_fraction(totals['Core_A']['tokens'][encoding], totals[arm]['tokens'][encoding]),
                         Surface_over_Core=_fraction(totals[arm]['tokens'][encoding], totals['Core_A']['tokens'][encoding]))
                         for encoding in ENCODINGS} for arm in ARMS} if allow else {}
        scopes[key] = dict(totals=totals, fractions=fractions,
            scope='component diagnostic; omitted closure is charged elsewhere' if key == 'root_component_diagnostic'
                  else 'actual complete files; no target-attainment verdict', cross_language_ratios_released=allow)
    pairs = {'legacy': [('A1', 'A0')], 'module': [('A1M', 'A0M'), ('A2', 'A0M'), ('A3', 'A2'), ('A3', 'A1M')],
             'profile_migration': [('A0M', 'A0'), ('A1M', 'A1')]}
    contrasts = {stratum: {scope: [dict(treatment=arm, baseline=baseline,
        tokens={encoding: dict(delta=values['totals'][arm]['tokens'][encoding] - values['totals'][baseline]['tokens'][encoding],
            treatment_over_baseline=_fraction(values['totals'][arm]['tokens'][encoding], values['totals'][baseline]['tokens'][encoding]))
            for encoding in ENCODINGS}) for arm, baseline in selected] for scope, values in scopes.items()}
        for stratum, selected in pairs.items()}
    return dict(files=counts, scopes=scopes, contrasts=contrasts, reuse_extrapolation='not-performed', target_attainment='not-assessed')


def measure(paths, binding_spec, *, counter_loader=load_counters, progress=lambda stage: None):
    progress('frozen-inputs')
    frozen = inputs()
    reports = {}
    for name in ('main', 'controlled', 'core_a'):
        progress(name + '-raw-receipt')
        reports[name] = read_receipt(paths[name])
    main, controlled, core = [reports[name] for name in ('main', 'controlled', 'core_a')]
    progress('controlled-reviewed-binding')
    binding = load_binding(binding_spec)
    progress('strict-prerequisites-and-fixed-compatibility')
    qualifications = qualify(main, controlled, core, binding, frozen)
    progress('counter-load-after-qualified-prerequisites')
    counters = counter_loader()
    progress('count-frozen-files')
    results = count_sources(frozen, counters)
    return dict(qualifications=qualifications, measurements=results,
                input_provenance=deepcopy(frozen['manifest']['files']), manifest_revision=MANIFEST_PIN,
                review_revision=REVIEW_PIN, controlled_binding=deepcopy(binding['value']))


def _save(path, value):
    temporary = path.with_name(path.name + '.tmp')
    require(not path.is_symlink() and not temporary.exists() and not temporary.is_symlink(), 'output was replaced')
    with temporary.open('x', encoding='utf-8') as stream:
        stream.write(json.dumps(value, indent=2, allow_nan=False) + '\n')
        stream.flush(); os.fsync(stream.fileno())
    temporary.replace(path)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('main', 'controlled', 'core-a'):
        parser.add_argument('--' + name, type=Path, required=True)
    parser.add_argument('--controlled-binding', required=True, help='reviewed immutable REV:PATH record')
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args(argv)
    out = args.output.absolute()
    require(out.resolve() == out and out.is_relative_to(OWNED) and out != OWNED, 'use a fresh owned accounting directory')
    require(not out.exists() and not out.is_symlink(), 'output already exists')
    relative_out = out.relative_to(ROOT).as_posix()
    same(git('check-ignore', relative_out).decode().strip(), relative_out, 'output is not ignored')
    out.mkdir(parents=True, mode=0o700)
    request = dict(main=str(args.main), controlled=str(args.controlled), core_a=str(args.core_a),
                   controlled_binding=args.controlled_binding)
    report = dict(format='ordering-ablation-source-accounting-result-1', status='running',
                  measurements_released=False, requested=request)
    _save(out / 'report.json', report)
    try:
        head = git('rev-parse', 'HEAD').decode().strip()
        report['source_revision'] = head
        report['stage'] = 'accountant-and-contract-pins'
        for path, revision in ((MANIFEST, MANIFEST_PIN), (REVIEW, REVIEW_PIN)):
            same(read_regular(ROOT / path), frozen_file(revision, path)[1], 'dirty accounting contract')
        implementation = Path(__file__).resolve().relative_to(ROOT).as_posix()
        require(git('status', '--porcelain', '--', implementation, MANIFEST, REVIEW) == b'', 'accountant/contract is dirty')
        def checkpoint(stage):
            report['stage'] = stage
            _save(out / 'report.json', report)
        result = measure(dict(main=args.main, controlled=args.controlled, core_a=args.core_a), args.controlled_binding,
                         progress=checkpoint)
        report['stage'] = 'final-HEAD-and-input-retention'
        same(git('rev-parse', 'HEAD').decode().strip(), head, 'HEAD changed during accounting')
        report.update(result, status='passed-qualified-authored-source-accounting', source_revision=head,
            implementation=dict(path=implementation, git_blob=git('rev-parse', head + ':' + implementation).decode().strip()),
            tokenizer=dict(package='tiktoken', version='0.12.0', encodings=list(ENCODINGS), method='encode_ordinary'),
            measurements_released=True, limits='Source-only exact files and diagnostic prefix; no N>1, API-query savings, performance, whole-agent or target-attainment claim.')
        directory = out / 'inputs'; directory.mkdir()
        source_inputs = inputs()
        retained = dict(source_inputs['files'])
        retained['K_primary'] = retained['K'][:source_inputs['manifest']['components']['K_primary']['byte_end_exclusive']]
        for name, raw in retained.items():
            with (directory / (name + '.vive')).open('xb') as stream: stream.write(raw)
        for name in ('manifest', 'review'):
            with (out / (name + '.json')).open('x', encoding='utf-8') as stream:
                stream.write(json.dumps(source_inputs[name], indent=2) + '\n')
        _save(out / 'report.json', report)
    except BaseException as error:
        report.update(status='failed', measurements_released=False, error=type(error).__name__ + ': ' + str(error))
        report.pop('measurements', None)
        _save(out / 'report.json', report)
        if isinstance(error, (KeyboardInterrupt, SystemExit)):
            raise
        print('FAIL:', error, file=sys.stderr); return 1
    print('PASS: qualified source-file accounting only; no whole-agent or target-attainment verdict.')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
