#!/usr/bin/env python3
"""Retain and independently recount the visible resource model cohort."""
import argparse
import copy
import json
from pathlib import Path
import re

from grader import ROOT, load_cases
from retain import expand
from provider import audit

USAGE_FIELDS = ('input_tokens', 'cache_creation_input_tokens',
                'cache_read_input_tokens', 'output_tokens')
LANGUAGES = ('surface', 'core')
ENCODINGS = ('cl100k_base', 'o200k_base')


def validate(data, counts=False):
    cohort = data['cohort']
    assert cohort['status'] == 'complete'
    assert re.fullmatch('[0-9a-f]{40}', cohort['source'])
    assert cohort['model'] == 'claude-opus-5-5' and cohort['effort'] == 'max'
    assert cohort['max_requests_per_task'] == 3
    cases = load_cases()
    order = [(task, language) for index, task in enumerate(cases)
             for language in (LANGUAGES if index % 2 == 0 else LANGUAGES[::-1])]
    assert [(t['id'], t['language']) for t in cohort['tasks']] == order
    review = data['manual_review']
    assert review['cohort_source'] == cohort['source']
    reviews = {(r['task'], r['language'], r['attempt']): r for r in review['accepted']}
    assert len(reviews) == len(review['accepted'])
    accepted_keys = set()
    audits = []
    encoders = {}
    if counts:
        import tiktoken
        assert tiktoken.__version__ == cohort['tokenizer_version'] == '0.12.0'
        encoders = {name: tiktoken.get_encoding(name) for name in ENCODINGS}
    totals = {language: dict(tasks_started=0, accepted=0, requests=0, first_pass=0,
              usage_complete=True, known_provider_tokens=0,
              visible_exchange_tokens={name: 0 for name in ENCODINGS}) for language in LANGUAGES}
    for task in cohort['tasks']:
        assert task['finished'] and 1 <= len(task['attempts']) <= 3
        total = totals[task['language']]
        total['tasks_started'] += 1
        for number, attempt in enumerate(task['attempts'], 1):
            assert attempt['number'] == number
            total['requests'] += 1
            audits.append(dict(task=task['id'], language=task['language'], attempt=number,
                               **audit(attempt['provider'])))
            usage = attempt['provider'].get('usage', {})
            complete = all(type(usage.get(k)) is int and usage[k] >= 0 for k in USAGE_FIELDS)
            assert attempt['usage']['complete'] == complete
            assert attempt['usage']['raw'] == usage
            total['usage_complete'] &= complete
            if complete:
                amount = sum(usage[k] for k in USAGE_FIELDS)
                assert attempt['usage']['total'] == amount
                assert attempt['usage']['input'] == sum(usage[k] for k in USAGE_FIELDS[:3])
                assert attempt['usage']['output'] == usage['output_tokens']
                total['known_provider_tokens'] += amount
            else:
                assert 'total' not in attempt['usage']
            assert attempt['response'] == attempt['provider'].get('result', '')
            fence = re.fullmatch(r'```[^\n`]*\n([\s\S]*?)\n```', attempt['response'].strip())
            source = fence[1]+'\n' if fence else attempt['response']
            assert attempt['source'] == source
            assert attempt['normalization'] == ('enclosing-fence-removed' if fence else 'none')
            for prior in task['attempts'][:number-1]:
                assert f"Previous submission {prior['number']}:\n"+prior['response'] in attempt['prompt']
                assert f"Checker feedback {prior['number']}:\n"+prior['model_feedback'] in attempt['prompt']
            for name in ENCODINGS:
                total['visible_exchange_tokens'][name] += attempt['visible_tokens'][name]
                if counts:
                    assert attempt['visible_tokens'][name] == sum(len(encoders[name].encode(
                        attempt[key], disallowed_special=())) for key in ('system', 'prompt', 'response'))
            grade = attempt['grade']
            if not grade['accepted']:
                assert grade['stage'] != 'accepted'
                continue
            assert number == len(task['attempts'])
            assert grade['stage'] == 'accepted'
            assert attempt['exit_code'] == 0 and not attempt['timed_out']
            assert not attempt['provider']['is_error']
            models = attempt['provider']['modelUsage']
            assert models and all(v['canonicalModel'] == k for k, v in models.items())
            rows = [c['expected'] for c in cases[task['id']]]
            reference = [{k: row[k] for k in ('status', 'words', 'allocation_attempts')}
                         | dict(elements_held=0, fault=None) for row in rows]
            assert grade['case_count'] == len(rows)
            modes = ('inline', 'shared') if task['language'] == 'surface' else ('direct',)
            profiles = ('reference', 'clang_O0', 'clang_O2', 'gcc_O2', 'sanitized')
            labels = {mode+'-'+profile for mode in modes for profile in profiles}
            assert set(grade['observations']) == labels
            commands = {c['label']: c for c in grade['commands']}
            assert len(commands) == len(grade['commands'])
            expected_commands = labels | {mode+'-'+profile+'-cc' for mode in modes for profile in profiles[1:]}
            expected_commands |= {mode+'-export' for mode in modes}
            if task['language'] == 'surface': expected_commands |= {mode+'-emit' for mode in modes}
            assert set(commands) == expected_commands
            assert all(c['exit_code'] == 0 and not c['timed_out'] for c in commands.values())
            for mode in modes:
                for profile in profiles:
                    label = mode+'-'+profile
                    wanted = reference if profile == 'reference' else rows
                    assert grade['observations'][label] == wanted
                    assert [json.loads(line) for line in commands[label]['stdout'].splitlines()] == wanted
                assert not commands[mode+'-sanitized']['stderr']
            key = (task['id'], task['language'], number)
            accepted_keys.add(key)
            assert reviews[key]['accepted_for_finite_task'] and reviews[key]['findings']
            if counts:
                for name, encoder in encoders.items():
                    assert len(encoder.encode(source, disallowed_special=())) == task['final_source_tokens'][name]
        assert task['accepted'] == task['attempts'][-1]['grade']['accepted']
        total['accepted'] += task['accepted']
        total['first_pass'] += task['attempts'][0]['grade']['accepted']
    assert set(reviews) == accepted_keys
    for language, total in totals.items():
        total['tokens_per_accepted_task'] = (total['known_provider_tokens']/total['accepted']
            if total['usage_complete'] and total['accepted'] else None)
        assert total == cohort['summary'][language]
    assert data['provider_audit'] == audits
    assert data['classification'] == 'visible teaching diagnostic with mixed model metadata'
    assert not data['controlled_single_model_comparison']
    assert {'surface-public-visibility', 'core-release-screen', 'mixed-model-usage'} <= {d['id'] for d in data['disclosures']}
    return data


def compact(record):
    pool, seen = {}, {}
    def visit(value):
        if isinstance(value, dict): value = {k: visit(v) for k, v in value.items()}
        elif isinstance(value, list): value = list(map(visit, value))
        key = json.dumps(value, sort_keys=True, separators=(',', ':'))
        if isinstance(value, (dict, list, str)) and len(key) > 500:
            if key not in seen:
                name = 'value-'+str(len(pool))
                seen[key] = name
                pool[name] = value
            return {'$ref': seen[key]}
        return value
    result = dict(schema_version=1, record=visit(record), pool=pool,
        provenance='Actual model prompts, replies, provider usage, command receipts and finite observations. '
        'Generated C and local process/session identifiers omitted; private path prefixes normalized; '
        'repeated values reversibly pooled. Retention and recounting are not new model/native execution.')
    assert expand(result) == record
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--raw', type=Path)
    parser.add_argument('--review', type=Path)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--check', type=Path)
    parser.add_argument('--counts', action='store_true')
    args = parser.parse_args()
    if args.check:
        validate(expand(json.loads(args.check.read_text())), counts=args.counts)
        print('PASS: resource model usage, source reviews and literal runtime observations')
        return
    assert args.raw and args.review and args.output
    data = dict(cohort=json.loads(args.raw.read_text()), manual_review=json.loads(args.review.read_text()),
        classification='visible teaching diagnostic with mixed model metadata',
        controlled_single_model_comparison=False, disclosures=[
            dict(id='surface-public-visibility', detail='The Surface primer used a private sum example without '
                'explicitly requiring public nominal declarations reachable from public signatures. '
                'Retain visibility failures and their repair costs; use corrected teaching in a new cohort.'),
            dict(id='core-release-screen', detail='The frozen Core shape screen required literal drop even though '
                'the supplied vector_drop wrapper also consumes the owner. A wrapper-only submission is '
                'a grader exclusion, not a language/compiler failure. Correct and qualify a later grader.'),
            dict(id='mixed-model-usage', detail='Core probe attempt 1 and larger_roundtrip attempt 1 list '
                'both Opus 5.5 and Opus 4.8. Their top-level usage differs from summed modelUsage. '
                'Retain both views without adding them together or claiming a controlled single-model ratio.')])
    data['provider_audit'] = [dict(task=t['id'], language=t['language'], attempt=a['number'],
                                  **audit(a['provider'])) for t in data['cohort']['tasks'] for a in t['attempts']]
    validate(data, counts=True)
    normalized = copy.deepcopy(data)
    for task in normalized['cohort']['tasks']:
        for attempt in task['attempts']:
            for key in ('session_id', 'uuid'): attempt['provider'].pop(key, None)
            for command in attempt['grade'].get('commands', []):
                if Path(command['argv'][0]).name == 'lake': command['argv'][0] = '$LAKE'
                command['stdout_bytes'] = len(command['stdout'].encode())
                if command['label'].endswith('-export'):
                    command['stdout'] = 'Generated C remains outside Git.'
    text = json.dumps(normalized).replace(str(args.raw.resolve().parent), '$RUNS').replace(str(ROOT), '$VIVE_ROOT')
    normalized = json.loads(text)
    # Prompts/replies must stay exact: path normalization is only for execution metadata.
    for raw_task, kept_task in zip(data['cohort']['tasks'], normalized['cohort']['tasks']):
        for raw, kept in zip(raw_task['attempts'], kept_task['attempts']):
            assert all(raw[k] == kept[k] for k in ('system', 'prompt', 'response', 'source'))
    validate(normalized, counts=True)
    args.output.write_text(json.dumps(compact(normalized), indent=2)+'\n')


if __name__ == '__main__':
    main()
