#!/usr/bin/env python3
"""Corrupt a completed saved replay; never execute a compiler or native program."""
import argparse
from copy import deepcopy
import importlib.util
import json
from pathlib import Path
import shutil
import sys
import tempfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('_selected9_saved_reader', HERE/'audit.py')
audit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audit)


def command_argv(data):
    data['commands'][0]['argv'].append('--unexpected')


def wrong_error_zero(data):
    spec, command = next((s, c) for s, c in zip(data['planned_actors'], data['commands'])
                         if s['kind'] == 'native' and s['unit'] == 'policy-keep-policy-inline'
                         and s['case'].startswith('R06'))
    value = json.loads(command['stdout'])
    value['words'][1] = value['outputs_after'][1] = 9
    command['stdout'] = json.dumps(value) + '\n'
    row = next(o for o in data['observations'] if o['backend'] == 'native' and
               o['unit'] == spec['unit'] and o['case'] == spec['case'] and o['mode'] == spec['mode'])
    row['actual_raw'] = deepcopy(value)
    row['actual_Result']['words'][1] = row['actual_Result']['outputs_after'][1] = 9


def shared_value_input(data):
    command = next(c for s, c in zip(data['planned_actors'], data['commands'])
                   if s['kind'] == 'snapshot' and s['subject'] == 'client' and s['unit'].endswith('-shared'))
    value = json.loads(command['stdout'])
    function = next(p for p in value['interface']['procedures'] if p['name'] == 'surface_export')
    function['formals'][0]['valueInput'] = True
    command['stdout'] = json.dumps(value) + '\n'


def published_trap_output(data):
    command = next(c for s, c in zip(data['planned_actors'], data['commands'])
                   if s['kind'] == 'native' and s['case'].startswith('A02'))
    value = json.loads(command['stdout'])
    value['outputs_after'] = [0, 0, 0]
    command['stdout'] = json.dumps(value) + '\n'


def missing_actor(data):
    data['commands'].pop()


def wrong_core_pin(data):
    data['actual_core_tools_built_from'] = data['source_revision']


def unsafe_retirement(data):
    data['cleanup'][0]['absent'] = False


CONTROLS = (command_argv, wrong_error_zero, shared_value_input,
            published_trap_output, missing_actor, wrong_core_pin, unsafe_retirement)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--report', required=True, type=Path)
    args = parser.parse_args()
    repo = next(p for p in HERE.parents if (p/'.git').exists())
    report = args.report.absolute()
    positive = audit.read(report, repo)
    original = json.loads(report.read_text())
    rejected = []
    with tempfile.TemporaryDirectory(prefix='vive-selected9-audit-') as scratch:
        copied = Path(scratch)/'replay'
        shutil.copytree(report.parent, copied)
        target = copied/'report.json'
        audit.read(target, repo)
        for mutate in CONTROLS:
            changed = deepcopy(original)
            mutate(changed)
            target.write_text(json.dumps(changed) + '\n')
            try:
                audit.read(target, repo)
            except ValueError as error:
                rejected.append(dict(control=mutate.__name__, reason=str(error)))
            else:
                raise ValueError('corrupted receipt was accepted: ' + mutate.__name__)
    print(json.dumps(dict(status='passed-seven-saved-replay-corruptions',
                          positive=positive, rejected=rejected), sort_keys=True))


if __name__ == '__main__':
    main()
