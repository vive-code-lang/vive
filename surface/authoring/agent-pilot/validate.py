"""Recheck retained observations and accounting, independently of summary claims."""
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent), str(HERE)]
from oracles import expected, inputs
from retain import expand


def require(condition, reason):
    if not condition:
        raise AssertionError(reason)


def same_json(actual, expected):
    """Compare JSON values and their types."""
    if type(actual) is not type(expected):
        return False
    if isinstance(expected, dict):
        return actual.keys() == expected.keys() and all(same_json(actual[k], v) for k, v in expected.items())
    if isinstance(expected, list):
        return len(actual) == len(expected) and all(same_json(a, b) for a, b in zip(actual, expected))
    return actual == expected


def commands_passed(commands):
    return all(same_json(c['exit_code'], 0) and c['timed_out'] is False for c in commands)


def check_seeds(cohort, order):
    require(cohort['seed_qualification_complete'] is True and cohort['repair_freeze'] == '5eb6436a',
            'repair seed qualification differs')
    seeds = cohort['seeds']
    require(set(seeds) == {name + '-' + language for name, language in order}, 'repair seed set differs')
    clamp_stages = {'surface': 'surface-check-and-lower', 'core': 'core-load-check-export'}
    for name, language in order:
        seed = seeds[name + '-' + language]
        source = HERE / 'repairs' / language / (name + '.vive')
        require(seed['source'] == source.read_text(), 'repair seed source differs')
        stage = clamp_stages[language] if name == 'clamp' else 'reference'
        grade = seed['grade']
        require(grade['accepted'] is False and grade['stage'] == stage, 'repair seed reached a different stage')
        if name != 'clamp':
            require(grade['feedback'].startswith('reference: input ') and commands_passed(grade['commands']),
                    'repair seed lacks a successful execution and Reference mismatch')


def check_accepted(task_id, grade):
    require(grade['stage'] == 'accepted', 'accepted grade has a different stage')
    rows = []
    for values in inputs(task_id):
        result = expected(task_id, values)
        ok = result['status'] == 'ok'
        rows.append(dict(inputs=list(values), ok=ok, words=[result['value']] if ok else [], fault=None))
    profiles = ('reference', 'clang-O0', 'clang-O2', 'gcc-O2', 'clang-san')
    require(same_json(grade['observations'], dict.fromkeys(profiles, rows)),
            f'{task_id}: retained observations differ from the independent oracle')
    require(same_json(grade['input_count'], len(rows)), f'{task_id}: input count differs')
    require(commands_passed(grade['commands']), f'{task_id}: accepted execution failed or timed out')
    sanitized = [c for c in grade['commands'] if c['label'] == 'clang-san']
    require(len(sanitized) == 1 and not sanitized[0]['stderr'], f'{task_id}: missing or noisy sanitizer execution')


def validate(record):
    data = expand(record)
    cohort = data['cohort']
    require(cohort['status'] == 'complete', 'incomplete cohort')
    tasks = json.loads((HERE.parent/'tasks.json').read_text())['tasks']
    order = [(task['id'], lang) for i, task in enumerate(tasks)
             for lang in (('surface', 'core') if i % 2 == 0 else ('core', 'surface'))]
    require([(t['id'], t['language']) for t in cohort['tasks']] == order, 'cohort task order differs')
    repairs = cohort.get('mode') == 'repairs'
    if repairs:
        check_seeds(cohort, order)
    totals = {lang: dict(known_provider_tokens=0, accepted=0, requests=0, first_submission_success=0)
              for lang in ('surface', 'core')}
    for task in cohort['tasks']:
        attempts = task['attempts']
        require(1 <= len(attempts) <= 3 and task['finished'] is True, 'unfinished task or unexpected attempt count')
        count = totals[task['language']]
        for attempt in attempts:
            if repairs:
                seed = cohort['seeds'][task['id'] + '-' + task['language']]
                require(seed['source'] in attempt['prompt'] and seed['model_feedback'] in attempt['prompt'],
                        'repair prompt omits its source or feedback')
            provider = attempt['provider']
            usage = provider['usage']
            tokens = [usage[k] for k in ('input_tokens', 'cache_creation_input_tokens',
                                         'cache_read_input_tokens', 'output_tokens')]
            require(all(type(n) is int and n >= 0 for n in tokens), 'provider token counts must be nonnegative integers')
            total = sum(tokens)
            recorded = attempt['usage']
            require(recorded['complete'] is True and same_json(recorded['total'], total) and same_json(recorded['raw'], usage),
                    'recorded usage differs from the provider')
            model = 'claude-opus-5-5'
            require(provider['modelUsage'][model]['canonicalModel'] == model, 'unexpected canonical model')
            count['requests'] += 1
            count['known_provider_tokens'] += total
            require(type(attempt['grade']['accepted']) is bool, 'attempt verdict must be a boolean')
            if attempt['grade']['accepted']:
                check_accepted(task['id'], attempt['grade'])
        require(task['accepted'] is attempts[-1]['grade']['accepted'], 'final attempt and task verdict differ')
        count['accepted'] += task['accepted']
        count['first_submission_success'] += attempts[0]['grade']['accepted']
    for language, counted in totals.items():
        summary = cohort['summary']['treatments'][language]
        require(same_json({k: summary[k] for k in counted}, counted), f'{language}: treatment summary differs from its attempts')
    return data


def check_counts(cohort):
    import tiktoken
    require(tiktoken.__version__ == '0.12.0', 'visible-token recount requires tiktoken 0.12.0')
    for name in cohort['tokenizers']:
        encoder = tiktoken.get_encoding(name)
        for task in cohort['tasks']:
            if task['accepted']:
                tokens = encoder.encode(task['attempts'][-1]['source'], disallowed_special=())
                require(same_json(task['final_source_tokens'][name], len(tokens)), f'{name}: accepted source count differs')
            for attempt in task['attempts']:
                measured = sum(len(encoder.encode(attempt[field], disallowed_special=()))
                               for field in ('system', 'prompt', 'response'))
                require(same_json(attempt['visible_tokens'][name], measured), f'{name}: visible exchange count differs')


if __name__ == '__main__':
    count = '--counts' in sys.argv
    for path in (p for p in sys.argv[1:] if p != '--counts'):
        data = validate(json.loads(Path(path).read_text()))
        if count:
            check_counts(data['cohort'])
        print(path + ': validated')
