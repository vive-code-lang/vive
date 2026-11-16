#!/usr/bin/env python3
"""Replay the original cleanup-role experiment with its frozen declaration inputs."""
import argparse
import copy
from dataclasses import asdict
import json
import importlib.util
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT))
from surface.tools.core_interface import query


# This profile predates authored Surface binding declarations. Its eligibility
# rows are a frozen experiment; current source programs go through SurfaceMain.
VALIDATOR_REV = 'b17b7a57b278b86afcef79b87287e9c3b01aca79'


def historical_validator():
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / 'eligibility.py'
        path.write_bytes(subprocess.check_output(
            ['git', 'show', f'{VALIDATOR_REV}:surface/compiler/bindings.py'], cwd=ROOT))
        spec = importlib.util.spec_from_file_location('frozen_cleanup_eligibility', path)
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        return module


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', default=os.environ.get('LAKE', shutil.which('lake')))
    parser.add_argument('--report', type=Path, required=True)
    args = parser.parse_args()
    report = {'status': 'running', 'passed': False, 'oracle_freeze_commit': '97b83f8',
              'validator_revision': VALIDATOR_REV, 'generated_surface_cleanup': False, 'cases': []}
    args.report.parent.mkdir(parents=True, exist_ok=True)

    def save():
        temp = args.report.with_suffix('.json.tmp')
        temp.write_text(json.dumps(report, indent=2) + '\n'); temp.replace(args.report)

    save()
    try:
        report['git_base'] = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
        validator = historical_validator()
        frozen = json.loads((HERE / 'cases.json').read_text())
        interface = query(HERE / frozen['source'], lake=args.lake)
        report['checked_declarations'] = len(interface['procedures'])
        for case in frozen['cases']:
            roles = copy.deepcopy(frozen['default'])
            for key, value in case['overrides'].items():
                target = roles
                parts = key.split('.')
                for part in parts[:-1]:
                    target = target[part]
                target[parts[-1]] = value
            details = None
            try:
                binding = validator.validate_cleanup(interface, roles)
                observed = 'eligible'
                details = asdict(binding)
            except validator.BindingError as error:
                observed = error.code
            assert observed == case['expected'], (case['id'], observed, case['expected'])
            report['cases'].append({'id': case['id'], 'observed': observed,
                                    **({'binding': details} if details else {})})
        # Later checks prove returned immutable call orders do not depend on a
        # caller mutating the JSON that was already validated.
        order = next(c['binding']['acquire']['formal_order'] for c in report['cases']
                     if c['id'] == 'different-formal-order')
        assert order == ('error', 'value', 'handle')
        selected = copy.deepcopy(frozen['default'])
        binding = validator.validate_cleanup(interface, selected)
        selected['acquire']['owner'] = 'overwritten'
        interface['procedures'].clear()
        assert binding.acquire.actuals({'value': 'input', 'handle': 'owned', 'error': 'failure'}) == ('input', 'owned', 'failure')
        try:
            binding.finish.actuals({'handle': 'owned'})
        except validator.BindingError as error:
            assert error.code == 'B_SHAPE'
        else:
            raise AssertionError('Missing caller error slot accepted')
        report.update(status='passed', passed=True, later_controls=['preserve-reordered-formals',
            'validated-call-independent-of-input-mutation', 'reject-missing-actual'], limitations=[
            'Role-shape eligibility only; full generated clients still require Core admission.',
            'No source import syntax, runtime cleanup or foreign grant is introduced.',
            'One monomorphic opaque nominal, retained read and consuming finalizer; no generalized protocol analysis.',
            'Scalar payload domains and error-combination policy remain separate obligations.'
        ])
        save()
        print(f'PASS: {len(report["cases"])} frozen binding cases and three later call-order controls')
        return 0
    except Exception as error:
        report.update(status='failed', passed=False, error=str(error)); save()
        print('FAIL:', error)
        return 1


if __name__ == '__main__':
    raise SystemExit(main())
