"""Audit a registered comparison's arithmetic; never certify its programs.

Provider-metered input/cache/output counts already include model-visible tools.
Visible-text tokenizer counts are separate instruments and must not be added.
"""
import argparse
from decimal import Decimal, InvalidOperation
from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
from math import isfinite
from pathlib import Path
from random import Random
import re
from statistics import median

if __package__:
    from .receipt import decode
else:
    from receipt import decode

FAMILIES = ('scalar', 'collections', 'resources', 'concurrency', 'foreign', 'maintenance')
LANGUAGES = ('surface', 'core')
USAGE = ('input', 'cache_create', 'cache_read', 'output')
MAX_RATIO = Fraction(1, 2)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def natural(value):
    return type(value) is int and value >= 0


def number(value):
    try:
        return float(value) if value is not None else None
    except OverflowError:
        return None


def registration_plan(registration):
    """Validate declared design only; a hash/revision is not a freeze attestation."""
    require(type(registration) is dict, 'registration must be an object')
    require(type(registration['schema_version']) is int and registration['schema_version'] == 2,
            'unsupported registration format')
    def revision(value):
        return type(value) is str and re.fullmatch('[0-9a-f]{40}', value)
    require(revision(registration['revision']) and revision(registration['grader_revision']),
            'declare registration and grader Git revisions')
    require(type(registration['treatment_revisions']) is dict
            and set(registration['treatment_revisions']) == set(LANGUAGES)
            and all(revision(v) for v in registration['treatment_revisions'].values()),
            'declare both treatment Git revisions')
    tasks = registration['tasks']
    require(type(tasks) is list and all(type(t) is dict for t in tasks), 'tasks must be an object list')
    require(all(type(t['id']) is str and t['id'] for t in tasks), 'task IDs must be nonempty text')
    require(all(revision(t['revision']) for t in tasks), 'declare each task Git revision')
    task_map = {t['id']: t for t in tasks}
    require(len(task_map) == len(tasks) >= 24, 'register at least 24 unique tasks')
    require(set(t['family'] for t in tasks) == set(FAMILIES), 'retain all six task families')
    require(all(t['mode'] in ('generation', 'repair') for t in tasks), 'unknown task mode')
    require({'generation', 'repair'} <= {t['mode'] for t in tasks}, 'include generation and repair')
    models = registration['models']
    require(type(models) is list, 'model configurations must be a list')
    require(all(type(m) is str and m for m in models), 'model configuration IDs must be nonempty text')
    require(len(models) >= 2 and len(set(models)) == len(models), 'register two distinct model configurations')
    encodings = registration['source_tokenizers']
    require(type(encodings) is list, 'source tokenizers must be a list')
    require(all(type(e) is str and e for e in encodings), 'tokenizer IDs must be nonempty text')
    require(len(encodings) >= 2 and len(set(encodings)) == len(encodings), 'name two versioned source tokenizers')
    repeats = registration['repetitions']
    require(type(repeats) is int and repeats > 0, 'register a positive repetition count')
    limit = registration.get('max_attempts_per_task')
    require(type(limit) is int and limit > 0, 'register a positive integer max_attempts_per_task')
    require(registration['source_scope'] == 'complete-authored-closure', 'count the complete authored closure')
    minimum = registration['minimum_accepted_per_treatment']
    require(type(minimum) is int and 1 <= minimum <= len(tasks)*repeats,
            'register an explicit attainable success floor')
    if 'paired_order' in registration:
        require(registration['paired_order'] == 'alternating-v1', 'unknown paired order')
    if 'paired_bootstrap' in registration:
        plan = registration['paired_bootstrap']
        require(type(plan) is dict and set(plan) == {'method', 'seed'}
                and plan['method'] == 'family-task-v1' and natural(plan['seed']),
                'paired_bootstrap needs family-task-v1 and a nonnegative integer seed')
    return task_map, models, encodings, repeats


def _pair(registration, index):
    # Direct indexing permits resuming even a very large plan without replaying it.
    block, task_index = divmod(index, len(registration['tasks']))
    model_index, repetition = divmod(block, registration['repetitions'])
    task = registration['tasks'][task_index]
    reverse = (model_index + repetition + task_index) % 2
    for language in reversed(LANGUAGES) if reverse else LANGUAGES:
        yield registration['models'][model_index], repetition, task['id'], language


def _schedule(registration, start, count):
    tasks, models, _, repeats = registration_plan(registration)
    require('paired_order' in registration, 'freeze paired_order before scheduling')
    pairs = len(tasks) * len(models) * repeats
    require(0 <= start < pairs and 1 <= count <= 256, 'choose a registered pair and 1 to 256 pairs')
    stop = min(pairs, start + count)
    rows = [dict(model=model, repetition=rep, task=task, language=language,
                 registration_revision=registration['revision'], task_revision=tasks[task]['revision'],
                 grader_revision=registration['grader_revision'],
                 treatment_revision=registration['treatment_revisions'][language],
                 finished=False, attempts=[])
            for index in range(start, stop)
            for model, rep, task, language in _pair(registration, index)]
    return dict(scope='planned-order', status='valid', start_pair=start, total_pairs=pairs,
                next_pair=stop if stop < pairs else None, records=rows,
                max_attempts_per_task=registration['max_attempts_per_task'],
                language_acceptance_established=False)


def _task_bootstrap(tasks, seed, counts, common, encodings):
    """Resample whole tasks within families, sharing draws across treatments and models."""
    rng = Random(seed)
    groups = [[key for key, task in tasks.items() if task['family'] == family] for family in FAMILIES]
    clusters = {key: [] for key in tasks}
    for pair in common:
        clusters[pair['task']].append(pair)
    totals = {}
    for language, state in counts.items():
        totals[language] = {key: [0, 0] for key in tasks}
        for row in state['records']:
            cost = totals[language][row['task']]
            cost[0] += row['known_provider_tokens']
            cost[1] += row['accepted']

    draws = 2000
    source = {e: [] for e in encodings}
    provider, inclusive, success = [], [], []
    for _ in range(draws):
        keys = [rng.choice(group) for group in groups for _ in group]
        pairs = [p for key in keys for p in clusters[key]]
        if pairs:
            ratios = [p['provider_ratio'] for p in pairs]
            if None not in ratios:
                provider.append(median(ratios))
            for e in encodings:
                ratios = [p['source_ratios'][e] for p in pairs]
                if None not in ratios:
                    source[e].append(median(ratios))
        (st, sa), (ct, ca) = (
            (sum(cost[key][0] for key in keys), sum(cost[key][1] for key in keys))
            for cost in (totals['surface'], totals['core']))
        success.append(Fraction(sa - ca, counts['surface']['planned_tasks']))
        if sa and ca and ct:
            inclusive.append(Fraction(st * ca, ct * sa))

    def interval(values):
        # Nearest-rank percentiles. Never silently condition on defined draws.
        if len(values) != draws:
            return dict(undefined=draws - len(values), interval95=None)
        values.sort()
        return dict(undefined=0, interval95=[values[draws // 40 - 1], values[39 * draws // 40 - 1]])

    return dict(method='family-task-v1', draws=draws, seed=seed,
                success_rate_difference=interval(success),
                matched_source_medians={e: interval(v) for e, v in source.items()},
                matched_provider_median=interval(provider), failure_inclusive_ratio=interval(inclusive))


def evaluate(registration, records):
    """Return conditional sample gates from supplied audited record claims.

    Caller must independently qualify task semantics, native outputs, metering,
    library equivalence and registration before interpreting these conditions.
    In particular, the provider adapter must establish disjoint input/cache/output
    categories; matching declared Git pins does not attest actual execution.
    Missing planned rows are malformed evidence, not silently unstarted tasks.
    Represent an unstarted/interrupted task explicitly with finished=False.
    """
    tasks, models, encodings, repeats = registration_plan(registration)
    require(type(records) is list and all(type(r) is dict for r in records), 'records must be an object list')
    require(len(records) == len(models) * repeats * len(tasks) * len(LANGUAGES),
            'record count does not match the registered plan')
    if 'paired_order' in registration:
        for index in range(len(records) // 2):
            for offset, expected in enumerate(_pair(registration, index)):
                row = records[2 * index + offset]
                require((row['model'], row['repetition'], row['task'], row['language']) == expected,
                        f'records differ from registered order at pair {index}')
    # Matching count, in-plan keys and uniqueness imply exact coverage.
    model_set = set(models)
    indexed = {}
    for row in records:
        require(row['model'] in model_set and row['task'] in tasks and row['language'] in LANGUAGES,
                'unregistered task, model or language')
        require(row['registration_revision'] == registration['revision']
                and row['task_revision'] == tasks[row['task']]['revision']
                and row['grader_revision'] == registration['grader_revision']
                and row['treatment_revision'] == registration['treatment_revisions'][row['language']],
                'stale declared registration/task/grader/treatment revision')
        require(type(row['repetition']) is int and 0 <= row['repetition'] < repeats,
                'repetition is outside the registered range')
        key = row['model'], row['repetition'], row['task'], row['language']
        require(key not in indexed, f'duplicate task record: {key}')
        indexed[key] = row

    strata = []
    for model in models:
        counts = {language: dict(planned_tasks=len(tasks)*repeats, started=0,
                    finished=0, accepted=0, first_success=0, attempts=0,
                    known_provider_tokens=0, usage_complete=True,
                    accepted_keys=set(), source_counts={}, records=[], protocol_violations=[])
                  for language in LANGUAGES}
        for repetition, task, language in product(range(repeats), tasks, LANGUAGES):
            row = indexed[model, repetition, task, language]
            state = counts[language]
            require(type(row['finished']) is bool, 'finished must be a Boolean')
            attempts = row['attempts']
            require(type(attempts) is list and all(type(a) is dict for a in attempts),
                    'attempts must be an object list')
            if len(attempts) > registration['max_attempts_per_task']:
                state['protocol_violations'].append(dict(task=task, repetition=repetition,
                    reason='attempt limit exceeded', observed=len(attempts), limit=registration['max_attempts_per_task']))
            state['started'] += bool(attempts)
            finished = row['finished']
            if not attempts:
                require(not finished, 'a finished task needs its attempts')
            elif finished and attempts[-1]['status'] == 'interrupted':
                state['protocol_violations'].append(dict(task=task, repetition=repetition,
                    reason='finished task ends in interruption'))
                finished = False
            state['finished'] += finished
            accepted = False
            public_attempts = []
            for i, attempt in enumerate(attempts):
                require(type(attempt['accepted']) is bool, 'accepted must be a Boolean')
                require(attempt['status'] in ('submitted', 'timeout', 'provider-error', 'interrupted'),
                        'unknown attempt status')
                require(not attempt['accepted'] or attempt['status'] == 'submitted',
                        'a failed request cannot supply accepted source')
                if accepted:
                    state['protocol_violations'].append(dict(task=task, repetition=repetition,
                                                            reason='attempt after acceptance'))
                accepted = attempt['accepted']
                state['attempts'] += 1
                usage = attempt['usage']
                require(type(usage) is dict and set(usage) == set(USAGE),
                        'declare a mapping of all four normalized usage fields')
                require(all(v is None or natural(v) for v in usage.values()),
                        'usage must be nonnegative integers or explicit unknowns')
                complete = all(v is not None for v in usage.values())
                state['usage_complete'] &= complete
                state['known_provider_tokens'] += sum(v for v in usage.values() if v is not None)
                public_attempts.append(dict(status=attempt['status'], accepted=attempt['accepted'],
                                            usage=dict(usage)))
                if i == 0:
                    state['first_success'] += attempt['accepted']
            accepted &= finished
            source = row.get('source_tokens')
            if source is not None:
                require(type(source) is dict and set(source) == set(encodings)
                        and all(natural(v) for v in source.values()),
                        'source counts must cover every registered tokenizer')
            if accepted:
                require(source is not None,
                        'accepted source needs every registered tokenizer count')
                key = repetition, task
                state['accepted'] += 1
                state['accepted_keys'].add(key)
                state['source_counts'][key] = source
            row_complete = all(v is not None for a in public_attempts for v in a['usage'].values())
            state['records'].append(dict(task=task, repetition=repetition,
                family=tasks[task]['family'], mode=tasks[task]['mode'],
                finished=finished, accepted=accepted, attempts=public_attempts,
                source_tokens=source,
                known_provider_tokens=sum(v for a in public_attempts for v in a['usage'].values() if v is not None),
                usage_complete=row_complete and finished))
            if not finished:
                # Even a known partial meter is only a lower bound for this task.
                state['usage_complete'] = False

        surface, core = (counts[language] for language in LANGUAGES)
        pairs = []
        for repetition, task in product(range(repeats), tasks):
            key = repetition, task
            source_ratios = {}
            if key in surface['accepted_keys'] and key in core['accepted_keys']:
                for encoding in encodings:
                    denominator = core['source_counts'][key][encoding]
                    source_ratios[encoding] = (Fraction(surface['source_counts'][key][encoding], denominator)
                                               if denominator else None)
                s = indexed[model, repetition, task, 'surface']
                c = indexed[model, repetition, task, 'core']
                def total(record):
                    values = [v for a in record['attempts'] for v in a['usage'].values()]
                    return sum(values) if all(v is not None for v in values) else None
                st, ct = total(s), total(c)
                ratio = Fraction(st, ct) if st is not None and ct else None
            else:
                ratio = None
            pairs.append(dict(task=task, family=tasks[task]['family'], mode=tasks[task]['mode'], repetition=repetition,
                              surface_accepted=key in surface['accepted_keys'],
                              core_accepted=key in core['accepted_keys'],
                              provider_ratio=ratio, source_ratios=source_ratios))

        def sample_median(values):
            return median(values) if values and all(v is not None for v in values) else None

        common = [p for p in pairs if p['surface_accepted'] and p['core_accepted']]
        source_medians = {e: sample_median([p['source_ratios'][e] for p in common]) for e in encodings}
        provider_median = sample_median([p['provider_ratio'] for p in common])
        complete = all(c['usage_complete'] and c['finished'] == c['planned_tasks']
                       and not c['protocol_violations'] for c in counts.values())
        for c in counts.values():
            c['provider_tokens_per_accepted'] = (Fraction(c['known_provider_tokens'], c['accepted'])
                                                if c['usage_complete'] and c['accepted'] else None)
        sc, cc = surface['provider_tokens_per_accepted'], core['provider_tokens_per_accepted']
        failure_ratio = sc / cc if sc is not None and cc else None
        no_core_only = core['accepted_keys'] <= surface['accepted_keys']
        family_coverage = all(any(p['family'] == f for p in common) for f in FAMILIES)
        ratios = [*source_medians.values(), provider_median, failure_ratio]
        conditions = dict(complete_accounting=complete, no_core_only_successes=no_core_only,
                          registered_success_floor=all(c['accepted'] >= registration['minimum_accepted_per_treatment']
                                                       for c in counts.values()),
                          all_families_have_accepted_pairs=family_coverage,
                          ratios_at_most_half=all(v is not None and v <= MAX_RATIO for v in ratios))

        def subgroup(field, value, *, exclude=False):
            def included(row):
                return (row[field] == value) != exclude

            treatments = {}
            for language, state in counts.items():
                rows = [r for r in state['records'] if included(r)]
                successes = sum(r['accepted'] for r in rows)
                known = sum(r['known_provider_tokens'] for r in rows)
                measured = all(r['usage_complete'] for r in rows)
                treatments[language] = dict(planned_tasks=len(rows), accepted=successes,
                    finished=sum(r['finished'] for r in rows), known_provider_tokens=known,
                    usage_complete=measured,
                    provider_tokens_per_accepted=Fraction(known, successes) if measured and successes else None)
            paired = [p for p in common if included(p)]
            s, c = (treatments[k]['provider_tokens_per_accepted'] for k in LANGUAGES)
            return dict(treatments=treatments, accepted_pairs=len(paired),
                matched_source_medians={e:sample_median([p['source_ratios'][e] for p in paired]) for e in encodings},
                matched_provider_median=sample_median([p['provider_ratio'] for p in paired]),
                failure_inclusive_ratio=s/c if s is not None and c else None)

        # Never let deleting the task with a missing meter manufacture a result.
        sensitivity = None
        if complete:
            sensitivity = {}
            for task in tasks:
                sample = subgroup('task', task, exclude=True)
                sample_ratios = [*sample['matched_source_medians'].values(),
                                 sample['matched_provider_median'], sample['failure_inclusive_ratio']]
                sample['ratios_at_most_half'] = all(v is not None and v <= MAX_RATIO for v in sample_ratios)
                sensitivity[task] = sample

        bootstrap = None
        if complete and 'paired_bootstrap' in registration:
            bootstrap = _task_bootstrap(tasks, registration['paired_bootstrap']['seed'], counts, common, encodings)

        for c in counts.values():
            del c['accepted_keys'], c['source_counts']
        strata.append(dict(model=model, treatments=counts, pairs=pairs,
                           matched_source_medians=source_medians,
                           matched_provider_median=provider_median,
                           leave_one_task_out=sensitivity,
                           paired_bootstrap=bootstrap,
                           families={f:subgroup('family', f) for f in FAMILIES},
                           modes={m:subgroup('mode', m) for m in ('generation', 'repair')},
                           failure_inclusive_ratio=failure_ratio, conditions=conditions,
                           conditional_sample_gate=all(conditions.values())))

    exact = {}
    def serializable(value, path=''):
        if isinstance(value, Fraction):
            exact[path] = dict(numerator=value.numerator, denominator=value.denominator)
            return number(value)
        if isinstance(value, dict):
            return {k: serializable(v, path+'/'+k.replace('~','~0').replace('/','~1')) for k, v in value.items()}
        if isinstance(value, list):
            return [serializable(v, path+'/'+str(i)) for i, v in enumerate(value)]
        return value

    result = serializable(dict(schema_version=1, scope='accounting-only', models=strata,
        declared_provenance=dict(registration=registration['revision'], grader=registration['grader_revision'],
            tasks={k:v['revision'] for k,v in tasks.items()}, treatments=registration['treatment_revisions']),
        conditional_sample_gate=all(s['conditional_sample_gate'] for s in strata),
        language_acceptance_established=False,
        limits='Arithmetic on supplied records only. Does not verify behavior, fairness, metering, '
               'registration freeze, confidence intervals, population non-inferiority or native correctness. '
               'No pooled-model result can hide a failing configuration.'))
    result['exact_rationals'] = exact
    return result


def check_registration(registration):
    tasks, models, _, repeats = registration_plan(registration)
    return dict(scope='registration-structure', status='valid',
                tasks_by_family={family: sum(task['family'] == family for task in tasks.values())
                                 for family in FAMILIES},
                model_configurations=len(models), repetitions=repeats,
                max_attempts_per_task=registration['max_attempts_per_task'],
                planned_records=len(tasks) * len(models) * repeats * len(LANGUAGES),
                language_acceptance_established=False)


class _DecimalToken:
    """Keep original digits until the registration encoder needs this number."""
    __slots__ = ('text',)

    def __init__(self, text):
        self.text = text

    def as_float(self):
        value = float(self.text)
        try:
            exact = isfinite(value) and Decimal(self.text) == Decimal(repr(value))
        except InvalidOperation:
            exact = False
        require(exact, 'JSON decimal does not round-trip as a finite number')
        return value if value else 0.0


def _read_evidence(path, *, binding):
    return decode(path.read_text(encoding='utf-8'), parse_float=_DecimalToken if binding else float)


def _registration_bytes(registration):
    return json.dumps(registration, sort_keys=True, separators=(',', ':'), ensure_ascii=False,
                      allow_nan=False, default=_DecimalToken.as_float).encode('utf-8')


def _registration_binding(registration, args):
    require(args.registration_sha256 is None or args.frozen_registration is not None,
            '--registration-sha256 requires the separate --frozen-registration file')
    canonical = _registration_bytes(registration)
    digest = sha256(canonical).hexdigest()
    binding = dict(registration_sha256=digest)
    if args.frozen_registration is not None:
        require(not args.input.samefile(args.frozen_registration),
                'frozen registration must be a separate input file')
        frozen = _read_evidence(args.frozen_registration, binding=True)
        require(type(frozen) is dict and set(frozen) == {'registration'},
                'frozen file must contain only the registration object under "registration"')
        require(canonical == _registration_bytes(frozen['registration']),
                'registration differs from the separate frozen registration')
        if args.registration_sha256 is not None:
            require(digest == args.registration_sha256,
                    'registration SHA-256 differs from the expected commitment')
        binding.update(frozen_registration_match=True,
                       expected_sha256_checked=args.registration_sha256 is not None)
    return binding


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', type=Path, help='JSON containing the registration and, for accounting, the records')
    parser.add_argument('--output', type=Path, required=True)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--registration-only', action='store_true', help='validate the declared design before collecting records')
    mode.add_argument('--schedule', type=int, nargs=2, metavar=('START', 'COUNT'),
                      help='read a frozen plan and emit up to 256 treatment pairs, starting at zero-based START')
    parser.add_argument('--frozen-registration', type=Path, metavar='FILE',
                        help='compare the complete registration with this separate registration.json')
    parser.add_argument('--registration-sha256', metavar='HEX',
                        help='externally saved lowercase SHA-256 for --schedule or --frozen-registration')
    args = parser.parse_args()
    if args.output.exists() or any(args.output.resolve() == path.resolve()
                                   for path in (args.input, args.frozen_registration) if path is not None):
        parser.error('output must be a new path; preserve the original registration and receipts')
    code = 0
    try:
        bind = args.registration_only or args.frozen_registration is not None or args.registration_sha256 is not None
        data = _read_evidence(args.input, binding=bind or args.schedule is not None)
        if args.schedule is not None:
            require(args.frozen_registration is None and type(data) is dict and set(data) == {'registration'},
                    '--schedule takes only the frozen registration as input')
            digest = sha256(_registration_bytes(data['registration'])).hexdigest()
            require(args.registration_sha256 == digest, '--schedule requires the matching --registration-sha256')
            result = _schedule(data['registration'], *args.schedule)
            result['registration_sha256'] = digest
        else:
            binding = _registration_binding(data['registration'], args) if bind else {}
            if args.registration_only:
                result = check_registration(data['registration'])
            else:
                result = evaluate(data['registration'], data['records'])
            result.update(binding)
    except (OSError, ValueError, KeyError, TypeError, RecursionError) as error:
        scope = 'registration-structure' if args.registration_only else 'accounting-only'
        if args.schedule is not None:
            scope = 'planned-order'
        result = dict(scope=scope, status='invalid-evidence', error=str(error),
                      conditional_sample_gate=False, language_acceptance_established=False)
        code = 2
    try:
        with args.output.open('x') as output:
            output.write(json.dumps(result, indent=2)+'\n')
    except FileExistsError:
        parser.error('output appeared during evaluation; preserve the existing file')
    return code


if __name__ == '__main__':
    raise SystemExit(main())
