"""Bounded R2 literal codecs and product checks; no language implementation import."""
from copy import deepcopy
import json
import posixpath
import re


def require(value, message):
    if not value:
        raise ValueError(message)


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), allow_nan=False)


def rows(original, additions):
    result = []
    require(len(original['cases']) == 34 and len(additions['cases']) == 5, 'changed independent39 inventory')
    for cohort, packet in [('original34', original), ('additive5', additions)]:
        for offered in packet['cases']:
            row = deepcopy(offered)
            row['cohort'] = cohort
            row['provider_kind'] = 'lease' if row['id'].startswith('L') else 'reader'
            row['template'] = posixpath.normpath(('additions/' if cohort == 'additive5' else '') + row['source'])
            require(not row['template'].startswith('../') and row['template'].endswith('.vive.in'), 'bad frozen template path')
            if cohort == 'original34':
                row['provider'] = {**deepcopy(original['provider']['default_controls']), **row['control_changes']}
            require(len(row['inputs']) in (1, 2, 3) and all(type(n) is int and 0 <= n < 2**64 for n in row['inputs']),
                    'wrong public input words')
            for policy in ('keep', 'replace'):
                value = result_literal(row[policy])
                if cohort == 'additive5':
                    require(row['public'][policy] == value and row['outputs_after'][policy] ==
                        (value['words'] if value['ok'] else [91, 92]), 'additive public codec disagrees with literal')
            result.append(row)
    expected = ['R%02d' % i for i in range(1, 32)] + ['L%02d' % i for i in range(1, 4)] + ['A%02d' % i for i in range(1, 6)]
    require([r['id'].split('-')[0] for r in result] == expected and len({r['id'] for r in result}) == 39,
            'missing/duplicated/reordered independent history')
    return result


def result_literal(answer):
    require(type(answer) is list and answer and answer[0] in ('Ok', 'Err', 'Trap'), 'invalid literal result')
    trap = answer[0] == 'Trap'
    require(len(answer) == (1 if trap else 2) and (trap or type(answer[1]) is int and 0 <= answer[1] < 2**64),
            'invalid literal payload')
    return dict(ok=not trap, words=[] if trap else [0 if answer[0] == 'Ok' else 1, answer[1]], fault=None)


def reference_literal(row, policy):
    return dict(inputs=row['inputs'], **result_literal(row[policy]))


def lease_events(events, reverse=False):
    names = dict(open='acquire', read='pulse', close='release')
    if reverse:
        names = {value: key for key, value in names.items()}
    result = []
    for event in events:
        head, separator, tail = event.partition(':')
        require(separator and head in names and tail, 'unexpected provider event prefix')
        result.append(names[head] + ':' + tail)
    return result


def native_literal(row, policy):
    """Expected REPORT record from frozen result/events and common custody contract.

    Only expectations are constructed here. Actual observer fields are never filled.
    """
    answer = result_literal(row[policy])
    events = lease_events(row['events'], reverse=True) if row['provider_kind'] == 'lease' else row['events']
    acquired = 0 if row.get('custody', {}).get('acquisitions') == 0 else 1
    reads = sum(e.startswith('read:') for e in events)
    closes = sum(e.startswith('close:') for e in events)
    require(closes == acquired and events[0].startswith('open:') and
        sum(e.startswith('open:') for e in events) == 1, 'inconsistent literal lifecycle')
    words = [*answer['words'], 0] if answer['ok'] else []
    return dict(ok=answer['ok'], words=words, outputs_before=[91, 92, 93],
        outputs_after=words if answer['ok'] else [91, 92, 93], events=events,
        acquisitions=acquired, read_attempts=reads, close_attempts=closes, finalizations=closes, live=0,
        physical=dict(live_before_open=0, live_after_open=acquired, live_at_each_read=[1] * reads,
            live_before_close=1 if acquired else None, live_after_close=0 if acquired else None,
            read_and_close_use_exact_opened_file=bool(reads or closes), logical_native_token=1 if acquired else None))


def check_native(actual, row, policy):
    require(canonical(actual) == canonical(native_literal(row, policy)), 'raw physical/event/counter/identity/output literal mismatch')
    view = deepcopy(actual)
    view['words'] = actual['words'][:2] if actual['ok'] else []
    view['outputs_before'] = actual['outputs_before'][:2]
    view['outputs_after'] = actual['outputs_after'][:2]
    if row['provider_kind'] == 'lease':
        view['events'] = lease_events(actual['events'])
    require(view['events'] == row['events'], 'Lease prefix-only projection differs from literal')
    return view


def native_arguments(row):
    p = row['provider']; values = p['bytes']
    require(len(values) <= 3 and all(type(v) is int and 0 <= v <= 255 for v in values), 'bad real-file seed')
    return [*row['inputs'], *([0] * (3 - len(row['inputs']))),
        *(int(p[k]) for k in ('open_refused', 'open_code', 'read_error_at', 'read_code', 'close_refused', 'close_code')),
        len(values), *values, *([0] * (3 - len(values)))]


def check_core_abi(interface, arity):
    found = [p for p in interface['procedures'] if p['name'] == 'surface_export']
    require(len(found) == 1, 'missing unique checked callable')
    p = found[0]
    require(all(not p[k] for k in ('params', 'keyParams', 'orderParams')), 'generic callable')
    expected = [(True, True, True)] * arity + [(False, True, False)] * 2
    require(len(p['formals']) == len(expected) and all(
        f['ty'] == dict(kind='word') and all(type(f[k]) is bool for k in ('entry', 'ok', 'err')) and
        tuple(f[k] for k in ('entry', 'ok', 'err')) == mask and
        all(f.get(k) is None for k in ('loanFrom', 'loanFromAny', 'pairedFrom'))
        for f, mask in zip(p['formals'], expected)), 'changed word/Result callable ABI')


def check_c_abi(text, arity):
    matches = re.findall(r'\bbool\s+vive_r2_entry\s*\(([^()]*)\)\s*\{', text)
    require(len(matches) == 1, 'missing unique typed C entry')
    params = matches[0].split(',')
    require(len(params) == arity + 2, 'wrong actual C input/result width')
    for i, value in enumerate(params):
        value = re.sub(r'\b(?:restrict|__restrict|__restrict__)\b', '', value).strip()
        pattern = r'uint64_t\s+\w+' if i < arity else r'uint64_t\s*\*\s*\w+'
        require(re.fullmatch(pattern, value), 'actual C callable type/order changed')


def provider_abi(interface, kind):
    nominal = 'Reader' if kind == 'reader' else 'Lease'
    names = ['open_reader', 'read_reader', 'close_reader'] if kind == 'reader' else ['acquire_lease', 'pulse_lease', 'release_lease']
    require([p['name'] for p in interface['procedures']] == names, 'wrong public provider closure')
    for p, mask in zip(interface['procedures'], [(False, True, False), (True, True, True), (True, False, False)]):
        require(all(not p[k] for k in ('params', 'keyParams', 'orderParams')) and len(p['formals']) == 2,
                'provider generic/formal width changed')
        a, b = p['formals']
        require(a['ty'] == dict(kind='nominal', name=nominal, arguments=[]) and
            tuple(a[k] for k in ('entry', 'ok', 'err')) == mask and b['ty'] == dict(kind='word') and
            tuple(b[k] for k in ('entry', 'ok', 'err')) == (False, True, True) and
            all(all(f.get(k) is None for k in ('loanFrom', 'loanFromAny', 'pairedFrom')) for f in (a, b)),
            'provider owner/data custody changed')
    ns = interface['nominals']
    require(len(ns) == 1 and ns[0]['name'] == nominal and ns[0]['resource'] is True and
        ns[0]['hostOwned'] is False and ns[0]['constructible'] is False and ns[0]['params'] == [] and
        ns[0]['fields'] == [] and ns[0].get('anchor') is None, 'provider nominal is not opaque ordinary resource')


def payload_guards(text, mapping, needs_read, source):
    """Recognize only default-emitter provider calls with immediate selected guards.

    Ordinary close guards Done0/Code63; separate trap cleanup has direct jumps.
    Unknown layouts fail this product gate rather than being silently accepted.
    """
    marks = {row['core_line']: (row['line'], row['column']) for row in mapping['mappings']}
    require(len(marks) == len(mapping['mappings']), 'duplicate product map line')
    source_lines = source.splitlines()
    facts = []; current = None; body = []
    for number, line in enumerate(text.splitlines(), 1):
        ins = line.strip()
        if re.match(r'^(?:private\s+)?proc\s+', ins):
            require(current is None, 'nested Core procedure'); current = ins; body = []
        elif ins == 'end' and current is not None:
            labels = {s[:-1]: index for index, (_, s) in enumerate(body) if re.fullmatch(r'\w+:', s)}
            for number, ins in body:
                match = re.fullmatch(r'call (open_reader|acquire_lease|read_reader|pulse_lease|close_reader|release_lease) '
                    r'(\w+) (\w+) -> (\w+) (\w+)', ins)
                if not match:
                    continue
                name, _, payload, good, bad = match.groups()
                first = []
                for label in (good, bad):
                    require(label in labels, 'missing same-procedure provider exit')
                    first.append(next((x for x in body[labels[label]+1:] if x[1] and not x[1].startswith('#')), None))
                require(all(first) and good != bad, 'empty/merged selected provider exits')
                mode = 'ordinary'
                require(number in marks and 1 <= marks[number][0] <= len(source_lines), 'missing original provider-call span')
                line, column = marks[number]
                at_using = source_lines[line - 1][column - 1:].startswith('using ')
                is_close = name in ('close_reader', 'release_lease')
                if is_close and at_using:
                    require(all(re.fullmatch(r'jump \w+', x[1]) for x in first), 'trap cleanup acquired ordinary payload guards')
                    mode = 'trap-cleanup'
                for edge, (at, instruction) in enumerate(first):
                    if name in ('open_reader', 'acquire_lease') and edge == 0:
                        continue  # Success binds an owner, not a Source scalar payload.
                    limit = 0 if name in ('close_reader', 'release_lease') and edge == 0 else 63
                    if mode == 'trap-cleanup':
                        continue
                    require(re.fullmatch(r'le ' + re.escape(payload) + ' ' + str(limit) + r' else \w+', instruction),
                            'missing first selected provider-payload domain guard')
                    require(marks.get(at) == marks.get(number) and marks.get(number) is not None,
                            'selected payload guard lost authored call origin')
                facts.append(dict(procedure=current, line=number, name=name, mode=mode))
            current = None
        elif current is not None:
            body.append((number, ins))
    require(current is None and any(f['name'] in ('open_reader', 'acquire_lease') for f in facts) and
        any(f['mode'] == 'trap-cleanup' for f in facts) and
        any(f['name'] in ('close_reader', 'release_lease') and f['mode'] == 'ordinary' for f in facts),
        'missing original owner/ordinary/cleanup product shape')
    require(any(f['name'] in ('read_reader', 'pulse_lease') for f in facts) == needs_read, 'changed reachable read-call cohort')
    return facts
