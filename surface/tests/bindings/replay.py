#!/usr/bin/env python3
"""Compare binding eligibility with cases frozen before the validator existed."""
import argparse
import copy
from dataclasses import asdict
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / 'surface'))
from compiler.bindings import BindingError, validate_cleanup
from compiler.core_interface import query


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', default=os.environ.get('LAKE', shutil.which('lake')))
    parser.add_argument('--report', type=Path, required=True)
    args = parser.parse_args()
    report = {'status': 'running', 'passed': False, 'oracle_freeze_commit': '97b83f8',
              'generated_surface_cleanup': False, 'cases': []}
    args.report.parent.mkdir(parents=True, exist_ok=True)

    def save():
        temp = args.report.with_suffix('.json.tmp')
        temp.write_text(json.dumps(report, indent=2) + '\n'); temp.replace(args.report)

    save()
    try:
        report['git_base'] = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip()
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
                binding = validate_cleanup(interface, roles)
                observed = 'eligible'
                details = asdict(binding)
            except BindingError as error:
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
        binding = validate_cleanup(interface, selected)
        selected['acquire']['owner'] = 'overwritten'
        interface['procedures'].clear()
        assert binding.acquire.actuals({'value': 'input', 'handle': 'owned', 'error': 'failure'}) == ('input', 'owned', 'failure')
        try:
            binding.finish.actuals({'handle': 'owned'})
        except BindingError as error:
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
