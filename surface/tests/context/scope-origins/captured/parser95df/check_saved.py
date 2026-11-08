# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Inspect retained data/streams without loading retained executable source."""
import argparse
import base64
import json
from pathlib import Path


def need(condition, reason):
    if not condition:
        raise RuntimeError(reason)


def load(root, path):
    return json.loads((root/path).read_bytes())


def inspect(root):
    data = Path('inputs/recipe-controls')
    controls = load(root, data/'CONTROLS.json')
    batch = load(root, data/'BATCH-CONTROLS.json')
    copies = load(root, data/'COPY-CONTROLS.json')['controls']
    expected_profile = load(root, data/'EXPECTED-PROFILE.json')
    expected_approval = (root/data/'APPROVAL-ORIGINAL.json').read_bytes()
    for mode, number in [('normal', 0), ('optimized', 1)]:
        report = load(root, 'pure/'+mode+'.json')
        need(report['status'] == 'passed-pure-independent-recipe-controls'
             and report['optimization'] == number and report['first_failure'] is None,
             'pure mode/status/first failure')
        for name, expected in [('metadata', controls['refusals']), ('batch_refusals', batch['refusals'])]:
            actual = report[name]
            need([row['id'] for row in actual] == [row['id'] for row in expected], 'complete ordered refusal IDs')
            for row, case in zip(actual, expected):
                need(row['outcome'] == 'controlled-ValueError'
                     and type(row['reason']) is str and bool(row['reason']), 'explicit controlled refusal')
                if name == 'metadata':
                    need(row['reason'] == case['expected_category']
                         and type(row['adjacent_positive_ordinal']) is int
                         and row['adjacent_positive_ordinal'] >= 2, 'ordinary category/adjacency')
                else:
                    need(row['descriptive_obligation'] == case['expected_category']
                         and type(row['adjacent_batch_positive_ordinal']) is int
                         and row['adjacent_batch_positive_ordinal'] >= 4, 'batch obligation/adjacency')
        need(len(report['metadata']) == 116 and len(report['batch_refusals']) == 53
             and [row['id'] for row in report['batch_positives']] == [row['id'] for row in batch['positive_fixtures']], 'nonvacuous complete cohorts')
        need([row['id'] for row in report['process_results']] == [row['id'] for row in batch['process_result_controls']], 'process row IDs')
        for row in report['process_results']:
            need([trial['id'] for trial in row['trials']] == [row['id']+'/approval', row['id']+'/batch-check']
                 and all(trial['outcome'] == 'controlled-ValueError' and trial['reason'] for trial in row['trials']), 'both process-result stages')
        need([row['id'] for row in report['copies']] == [row['id'] for row in copies]
             and all(row['outcome'] == 'preserved' for row in report['copies']), 'complete copy cohort')
        need(report['adjacent_complete_positive_calls'] == 135
             and report['complete_batch_positive_calls'] == 56 and report['fake_Git_reads'] == 780
             and report['actual_processes'] == report['actual_Git_processes'] == report['encoding_calls'] == 0
             and all(type(value) is int and value == 0 for value in report['guards'].values()), 'finite counts/zero guarded effects')
        need((root/('pure/'+mode+'.stderr')).read_bytes() == b'', 'pure empty stderr')
        intake = load(root, 'metadata/'+mode+'/report.json')
        need(intake['status'] == 'passed-read-only-metadata' and intake['optimization'] == number
             and intake['first_failure'] is None and intake['member_payload_reads'] == 0
             and len(intake['calls']) == 2 and all(value == 0 for value in intake['guards'].values()), 'real intake scope')
        for index, expected in [(0, expected_approval), (1, (root/data/'fixtures/batch44.check.bin').read_bytes())]:
            prefix = root/('metadata/'+mode+'/'+str(index))
            need(Path(str(prefix)+'.stdout').read_bytes() == expected
                 and Path(str(prefix)+'.stderr').read_bytes() == b'', 'literal real Git output')
        need((root/('metadata/'+mode+'/1.stdin')).read_bytes() == (root/data/'fixtures/batch44.requests.bin').read_bytes(), 'complete addressed stdin')
    encoding = load(root, 'encoding/report.json')
    need(encoding['status'] == 'passed-data-only-encoding' and encoding['first_failure'] is None
         and encoding['encoded_members'] == 43 and encoding['payload_bytes'] == 503440
         and len(encoding['calls']) == 3 and all(value == 0 for value in encoding['guards'].values()), 'encoding scope')
    installation = Path('encoding/installation')
    need(load(root, installation/'profile.json') == expected_profile
         and (root/installation/'approval.json').read_bytes() == expected_approval, 'complete saved profile/approval')
    approval = json.loads(expected_approval)
    rows = [*approval['members'], approval['bootstrap']]
    raw = (root/'encoding/2.stdout').read_bytes()
    need(len(raw) == 505741, 'complete full Git batch')
    offset, payloads = 0, []
    for row in rows:
        header = (row['blob']+' blob '+str(row['bytes'])+'\n').encode('ascii')
        need(raw[offset:offset+len(header)] == header, 'saved ordered object header')
        offset += len(header)
        payloads.append(raw[offset:offset+row['bytes']]); offset += row['bytes']
        need(raw[offset:offset+1] == b'\n', 'saved payload delimiter'); offset += 1
    need(offset == len(raw), 'saved empty batch tail')
    bundle = load(root, installation/'bundle.json')
    need(len(bundle['members']) == 43, 'complete encoded members')
    for row, member, raw in zip(approval['members'], bundle['members'], payloads[:-1]):
        need(member['module'] == row['module'] and base64.b64decode(member['source_b64'], validate=True) == raw, 'all decoded member bytes')
    need((root/installation/'captured_loader.py').read_bytes() == payloads[-1], 'bootstrap bytes')
    metadata = load(root, installation/'manifest.json')
    need(metadata['members'] == approval['members'] and metadata['installation'] == encoding['installation']
         == '865b5e815c8650e2206e69eae7a3e871f8c7dc37', 'complete saved encoding association')
    print(json.dumps(dict(status='passed-saved-byte-inspection', modes=2, ordinary=116, batch=53,
                          process_subtrials=8, copies=6, Git_metadata_reads=4, encoded_members=43)))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--evidence', type=Path, required=True)
    inspect(parser.parse_args().evidence)
