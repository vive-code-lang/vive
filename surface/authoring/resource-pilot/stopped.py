#!/usr/bin/env python3
"""Retain the stopped v2 request without turning a provider refusal into a grade."""
import argparse
import copy
import json
from pathlib import Path
import re

from cohort import compact, ENCODINGS, USAGE_FIELDS
from provider import audit
from retain import expand


def validate(data, counts=False):
    cohort = data['cohort']
    assert cohort['status'] == 'interrupted'
    assert cohort['protocol'] == 'resource-generation-v2'
    for key in ('source', 'qualification_source', 'core_tools_built_from'):
        assert re.fullmatch('[0-9a-f]{40}', cohort[key])
    assert cohort['qualification_source'] == cohort['core_tools_built_from']
    assert cohort['model'] == 'claude-opus-5-5' and cohort['effort'] == 'max'
    assert len(cohort['tasks']) == 1
    task = cohort['tasks'][0]
    assert (task['id'], task['language']) == ('application', 'surface')
    assert not task['accepted'] and not task.get('finished', False)
    assert len(task['attempts']) == 1
    attempt = task['attempts'][0]
    assert attempt['number'] == 1 and attempt['exit_code'] == 1
    assert not attempt['timed_out']
    provider = attempt['provider']
    assert provider['is_error'] and provider['stop_reason'] == 'refusal'
    assert provider['terminal_reason'] == 'api_error'
    assert attempt['response'] == provider['result'] == attempt['source']
    assert attempt['response'] and attempt['normalization'] == 'none'
    assert attempt['grade'] == dict(accepted=False, stage='provider-error',
                                    feedback='No successful source submission returned.')
    checked = audit(provider)
    assert checked['comparable'] and attempt['provider_audit'] == checked
    usage = provider['usage']
    amount = sum(usage[key] for key in USAGE_FIELDS)
    assert attempt['usage'] == dict(complete=True, input=sum(usage[k] for k in USAGE_FIELDS[:3]),
        output=usage['output_tokens'], total=amount, raw=usage)
    if counts:
        import tiktoken
        assert tiktoken.__version__ == cohort['tokenizer_version'] == '0.12.0'
        for name in ENCODINGS:
            encoder = tiktoken.get_encoding(name)
            assert attempt['visible_tokens'][name] == sum(len(encoder.encode(
                attempt[key], disallowed_special=())) for key in ('system', 'prompt', 'response'))
    for language in ('surface', 'core'):
        started = language == 'surface'
        assert cohort['summary'][language] == dict(tasks_started=int(started), accepted=0,
            requests=int(started), first_pass=0, usage_complete=started,
            known_provider_tokens=amount if started else 0, tokens_per_accepted_task=None,
            visible_exchange_tokens=attempt['visible_tokens'] if started else dict.fromkeys(ENCODINGS, 0))
    assert data['classification'] == 'provider-refused; no language submission'
    assert data['language_grading_run'] is False
    assert data['controlled_single_model_comparison'] is False
    assert data['comparison_ratio'] is None
    assert data['provider_tokens'] == amount > 0
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--raw', type=Path)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--check', type=Path)
    parser.add_argument('--counts', action='store_true')
    args = parser.parse_args()
    if args.check:
        validate(expand(json.loads(args.check.read_text())), counts=args.counts)
        print('PASS: stopped request, actual usage and absence of language grading')
        return
    assert args.raw and args.output
    cohort = json.loads(args.raw.read_text())
    data = dict(cohort=cohort, classification='provider-refused; no language submission',
        language_grading_run=False, controlled_single_model_comparison=False,
        comparison_ratio=None, provider_tokens=cohort['summary']['surface']['known_provider_tokens'])
    validate(data, counts=True)
    retained = copy.deepcopy(data)
    for key in ('session_id', 'uuid'):
        retained['cohort']['tasks'][0]['attempts'][0]['provider'].pop(key, None)
    validate(retained, counts=True)
    args.output.write_text(json.dumps(compact(retained), indent=2)+'\n')


if __name__ == '__main__':
    main()
