#!/usr/bin/env python3
"""Price frozen language files only after the three exact qualification gates."""
import argparse
from copy import deepcopy
from fractions import Fraction
from importlib import import_module, metadata
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT))
shared = import_module('surface.tests.host-ordering.algorithm.ablation.accounting.account')
require, same, decode, git = shared.require, shared.same, shared.decode, shared.git
frozen_file, immutable, relative = shared.frozen_file, shared.immutable, shared.relative
HERE = 'surface/tests/projection-catalog/'
PLAN_PIN = 'ad03ecaa800e0921fd9775e129e3e650cd074acf'
PACKET_PIN = '9bdabd7ed6c9713dd8d4bb913df891afc35eacac'
HELPER_PIN = '7911b1f974b9b203a89f96ce4296ccc2e162c505'
HELPER_PATH = 'surface/tests/host-ordering/algorithm/ablation/accounting/account.py'
MODULES = {
    'runtime13': (HERE + 'runtime.py', 'surface.tests.projection-catalog.runtime'),
    'tools2': (HERE + 'tools.py', 'surface.tests.projection-catalog.tools'),
    'joint23': (HERE + 'accounting/qualification.py', 'surface.tests.projection-catalog.accounting.qualification'),
}
ENCODINGS = ('cl100k_base', 'o200k_base')
ROLES = ('G', 'E', 'K', 'P', 'H')
SCOPES = {'root': {name: [name] for name in ('G', 'E', 'K')},
          'complete_loaded': {name: [name, 'P', 'H'] for name in ('G', 'E', 'K')}}
LIMITS = ('Qualified informed two-getter development diagnostic. Complete language-source totals charge '
          'P/H once per task with equal factoring; they exclude compiler products, host observer/binding '
          'implementation, teaching, retrieval, requests and repairs. No whole-agent, universal 2x, '
          'timing, deployment-size or native-proof result. Cold language-source and loaded totals '
          'coincide here; actual distinct reuse/edit work remains unmeasured.')


def inputs():
    specs = {
        'G': (PACKET_PIN, HERE + 'program.vive'),
        'E': (PACKET_PIN, HERE + 'cases.json'),
        'K': (PLAN_PIN, HERE + 'accounting/control.vive'),
        'P': ('c642f77a8de9e3138e9112d0a645eae759f83959', 'surface/tests/host-ordering/algorithm/provider.vive'),
        'H': ('062c7bfb846537c8f4d7c13666584d65e45c7fb6', 'core/bench/defradb-ordering/host.vive'),
    }
    files, origins = {}, {}
    for role, (revision, path) in specs.items():
        blob, raw = frozen_file(revision, path)
        origin = dict(revision=revision, path=path, git_blob=blob)
        if role == 'E':
            packet = decode(raw)
            rows = [row for row in packet['treatments'] if row['id'] == 'explicit-prototypes']
            require(len(rows) == 1 and set(rows[0]['files']) == {'source.vive'}, 'changed explicit control')
            raw = rows[0]['files']['source.vive'].encode('utf-8')
            edit = packet['control_transformation']
            require(files['G'].count(edit['before'].encode()) == 1, 'ambiguous declaration substitution')
            same(raw, files['G'].replace(edit['before'].encode(), edit['after'].encode(), 1), 'changed prototype control')
            origin['selector'] = 'treatments[id=explicit-prototypes].files[source.vive]'
        same(raw.decode('utf-8').encode('utf-8'), raw, 'nonroundtripping UTF-8')
        files[role] = raw
        origins[role] = dict(origin, utf8_bytes=len(raw))
    return files, origins


def qualify(spec):
    require(type(spec) is str and spec.count(':') == 1, 'use an immutable binding REV:PATH')
    revision, path = spec.split(':', 1)
    immutable(revision)
    same(git('rev-parse', '--verify', revision + '^{commit}').decode().strip(), revision,
         'binding must name an exact commit')
    binding_blob, raw = frozen_file(immutable(revision), relative(path))
    binding = decode(raw)
    same(sorted(binding), ['format', 'gates', 'plan'], 'wrong binding fields')
    same(binding['format'], 'projection-accounting-binding-1', 'wrong binding format')
    plan_path = HERE + 'accounting/PLAN.md'
    same(binding['plan'], dict(revision=PLAN_PIN, path=plan_path,
                             git_blob=frozen_file(PLAN_PIN, plan_path)[0]), 'changed accounting scope')
    same(list(binding['gates']), list(MODULES), 'missing/extra/reordered qualification gates')
    same(shared.read_regular(ROOT / HELPER_PATH), frozen_file(HELPER_PIN, HELPER_PATH)[1], 'shared accountant helper changed')
    require(git('status', '--porcelain', '--', HELPER_PATH) == b'', 'dirty accountant helper')
    gates = {}
    for name, (validator_path, module_name) in MODULES.items():
        row = binding['gates'][name]
        same(sorted(row), ['core_tools_built_from', 'receipt', 'source_revision', 'validator'], 'wrong gate fields')
        source = immutable(row['source_revision'])
        immutable(row['core_tools_built_from'])
        validator_blob, validator_raw = frozen_file(source, validator_path)
        same(row['validator'], dict(path=validator_path, git_blob=validator_blob), 'unapproved validator')
        receipt_path = relative(row['receipt']['path'])
        require(receipt_path.startswith('docs/research/results/') and receipt_path.endswith('.json.gz'), 'unapproved receipt path')
        archive_blob, archive = frozen_file(revision, receipt_path)
        same(row['receipt'], dict(path=receipt_path, git_blob=archive_blob), 'changed archive binding')
        receipt = shared.unpack_receipt(archive)
        for key in ('source_revision', 'core_tools_built_from'):
            same(receipt[key], row[key], 'wrong gate execution pin')
        same(receipt['source_objects'][validator_path], validator_blob, 'validator was not executed')
        same(shared.read_regular(ROOT / validator_path), validator_raw, 'current validator differs')
        for leaf, blob in receipt['source_objects'].items():
            if leaf.endswith('.py'):
                actual_blob, actual_raw = frozen_file(source, leaf)
                same(actual_blob, blob, 'wrong executed Python dependency')
                same(shared.read_regular(ROOT / leaf), actual_raw, 'current Python dependency differs: ' + leaf)
                require(git('status', '--porcelain', '--', leaf) == b'', 'dirty Python dependency')
        require(git('status', '--porcelain', '--', validator_path) == b'', 'dirty validator')
        for parent in ('surface', 'surface/tests', 'surface/tests/projection-catalog',
                       'surface/tests/projection-catalog/accounting', 'surface/tests/host-ordering',
                       'surface/tests/host-ordering/algorithm', 'surface/tests/cross_layer', 'surface/tools'):
            initializer = ROOT / parent / '__init__.py'
            require(not initializer.exists() and not initializer.is_symlink(), 'unreviewed initializer')
        gates[name] = import_module(module_name).validate_report(receipt)
    return dict(binding=dict(revision=revision, path=path, git_blob=binding_blob), gates=gates)


def fraction(numerator, denominator):
    require(type(numerator) is int and numerator > 0 and type(denominator) is int and denominator > 0,
            'nonpositive or noninteger token total')
    value = Fraction(numerator, denominator)
    return dict(numerator=value.numerator, denominator=value.denominator)


def analyze(files, counts):
    same(list(files), list(ROLES), 'wrong complete file order')
    same(list(counts), list(ROLES), 'wrong counted file order')
    for row in counts.values():
        same(list(row), list(ENCODINGS), 'wrong encodings')
        require(all(type(n) is int and n > 0 for n in row.values()), 'invalid token count')
    totals = {scope: {name: {encoding: sum(counts[role][encoding] for role in roles)
                              for encoding in ENCODINGS} for name, roles in arms.items()}
              for scope, arms in SCOPES.items()}
    comparisons = {scope: {name: {encoding: dict(
        Surface_over_Core=fraction(arms[name][encoding], arms['K'][encoding]),
        Core_over_Surface=fraction(arms['K'][encoding], arms[name][encoding]),
        meets_local_2x=2 * arms[name][encoding] <= arms['K'][encoding])
        for encoding in ENCODINGS} for name in ('G', 'E')} for scope, arms in totals.items()}
    ceilings = {encoding: dict(common_setup=counts['P'][encoding] + counts['H'][encoding],
        Core_over_zero_Surface=fraction(totals['complete_loaded']['K'][encoding],
                                       counts['P'][encoding] + counts['H'][encoding])) for encoding in ENCODINGS}
    return dict(files={name: dict(utf8_bytes=len(files[name]), tokens=counts[name]) for name in ROLES},
                scopes=deepcopy(SCOPES), totals=totals, comparisons=comparisons,
                common_setup_ceiling=ceilings, observed_reuse='unrun', whole_agent_gate='open', limits=LIMITS)


def load_counter():
    require(metadata.version('tiktoken') == '0.12.0', 'requires pinned tiktoken 0.12.0')
    package = import_module('tiktoken')
    encoders = {name: package.get_encoding(name) for name in ENCODINGS}
    return lambda encoding, text: len(encoders[encoding].encode_ordinary(text))


def measure(binding, counter_factory=load_counter):
    qualification = qualify(binding)
    files, origins = inputs()
    counter = counter_factory()  # Loading a tokenizer before the exact gates is forbidden.
    counts = {name: {encoding: counter(encoding, raw.decode('utf-8')) for encoding in ENCODINGS}
              for name, raw in files.items()}
    return dict(format='projection-complete-source-counts-1', qualification=qualification,
                sources=origins, tokenizer=dict(package='tiktoken', version='0.12.0',
                encodings=list(ENCODINGS), method='encode_ordinary'), **analyze(files, counts))


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--binding', required=True, help='reviewed immutable REV:PATH binding')
    parser.add_argument('--report', type=Path, required=True)
    args = parser.parse_args(argv)
    out = args.report.absolute()
    require(out.resolve() == out and out.is_relative_to(ROOT / '.local/object-model-research')
            and out.suffix == '.json' and not out.exists(), 'use a fresh owned ignored JSON report')
    source = git('rev-parse', 'HEAD').decode().strip()
    own_path = HERE + 'accounting/account.py'
    own_blob, own_raw = frozen_file(source, own_path)
    same(shared.read_regular(ROOT / own_path), own_raw, 'uncommitted accountant')
    require(git('status', '--porcelain', '--', own_path) == b'', 'dirty accountant')
    result = dict(source_revision=source, accountant=dict(path=own_path, git_blob=own_blob),
                  **measure(args.binding))
    out.parent.mkdir(parents=True, exist_ok=True)
    with out.open('x', encoding='utf-8') as stream:
        stream.write(json.dumps(result, indent=2, allow_nan=False) + '\n')
    print('Qualified complete-file source counts written; whole-agent gate remains open.')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
