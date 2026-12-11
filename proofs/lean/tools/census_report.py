# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Aggregate and pair the individual observations in two census archives."""
from collections import Counter, defaultdict
from pathlib import Path
import json

from .census_archive import observations


CAPTURED = {
    'sourceTasks': 'sourceTaskChanges',
    'sourceHost': 'sourceHostChanges',
    'sourceCommand': 'sourceCommandChanges',
    'sourceText': 'sourceTextChanges',
    'sourceDomains': 'sourceDomainChanges',
    'sourceHostDomains': 'sourceHostDomainChanges',
    'sourceDivergence': 'sourceDivergenceChanges',
    'sourceTermination': 'sourceTerminationChanges',
}


def state(row):
    if 'failed' in row:
        return 'failed'
    if 'unavailable' in row:
        return 'unavailable'
    return 'admitted'


def grammar_profile(g):
    if g['profile'] == 'logical' and g['rawCore'] and g['retained']:
        return 'logical with raw Core'
    return g['profile']


def forwarded(group, row):
    """Separate named public observations from compiler-generated helper bodies."""
    total = group.setdefault('publicCalls', Counter())
    claims = group.setdefault('publicClaims', defaultdict(Counter))
    recipe = row['input']['generated']
    names = recipe.get('names', [])
    total['declared'] += len(names)
    total['scoped'] += len(recipe.get('scoped', []))
    for proc in row.get('local', ()):
        if proc['procedure'] in names and 'specification' in proc:
            total[proc['specification']['status']] += 1
            for name, claim in proc['coverage'].get('proofs', {}).items():
                claims[name][claim['status']] += 1


def worker_inventories(spec):
    return ((key, value) for key, value in spec.items() if isinstance(value, dict) and 'workers' in value)


def summary(rows):
    groups = {}

    def counts():
        return dict(inputs=Counter(), typing=Counter(), declarations=Counter(),
                    certificates=Counter(), modules=Counter(), roots=Counter(), storage=Counter(), clientReaders=Counter(),
                    claims=defaultdict(Counter), grammar=defaultdict(Counter))

    for row in rows:
        kind = row['input']['kind']
        if kind not in groups:
            groups[kind] = counts()
        group = groups[kind]
        inputs = group['inputs']
        inputs['queried'] += 1
        inputs[state(row)] += 1
        if kind == 'forwarding':
            forwarded(group, row)
        if 'local' not in row:
            continue
        if g := row.get('grammar'):
            group['grammar'][grammar_profile(g)][g['status']] += 1
        if composed := row.get('composition'):
            original = group.setdefault('composition', defaultdict(Counter))
            original[grammar_profile(row['grammar'])][composed['status']] += 1
            if prepared := composed.get('prepared'):
                revised = group.setdefault('compositionPrepared', Counter())
                revised[prepared['status']] += 1
                revised['rewritten'] += prepared.get('rewritten', False)
                revised['compared'] += 'matchesCapturedText' in prepared
                revised['matched'] += prepared.get('matchesCapturedText', False)
        for key in CAPTURED:
            unit = 'parents' if key == 'sourceTasks' else 'entries'
            for item in row.get(key, {}).values():
                totals = group.setdefault(key, Counter())
                totals[unit] += 1
                totals[item['status']] += 1
                if key in ('sourceText', 'sourceDomains', 'sourceDivergence', 'sourceTermination'):
                    if 'route' in item:
                        group.setdefault(key + 'Routes', Counter())[item['route']] += 1
                else:
                    totals['unrestricted'] += item.get('unrestricted', False)
        if module := row.get('moduleCertificate'):
            group['modules'][module['status']] += 1
            if module.get('roots') == []:
                group['modules']['empty'] += 1
        if supplied := row.get('supplied'):
            group['clientReaders'][supplied['reader']] += 1
        group['typing'][row['declarationTyping']['typing']['status']] += 1
        with_roots = False
        for entry in row['local']:
            group['declarations'][entry['kind']] += 1
            if 'specification' not in entry:
                continue
            with_roots = True
            spec = entry['specification']
            group['certificates'][spec['status']] += 1
            if spec['status'] == 'certified':
                group['roots'][spec['rootKind']] += 1
                group['roots']['providerPresent'] += bool(spec['providers'])
                group['roots']['parallelGates'] += spec['parallelGates']
                group['roots']['usesSchedule'] += spec['usesSchedule']
                group['storage'][spec['storage']] += 1
            for name, inventory in worker_inventories(spec):
                totals = group.setdefault(name, dict(entries=Counter(), workers=Counter()))
                totals['entries'][inventory['status']] += 1
                totals['workers'][inventory['status']] += len(inventory['workers'])
            public = entry['coverage']
            if 'error' in public:
                group['claims']['query']['unsupported'] += 1
            for name, claim in public.get('proofs', {}).items():
                group['claims'][name][claim['status']] += 1
                if name in ('nativeWordDecisions', 'nativeTagDecisions') and 'counts' in claim:
                    sites = group.setdefault('decisionSites', {}).setdefault(name, defaultdict(Counter))
                    sites[claim['status']].update(claim['counts'])
                if direction := claim.get('direction'):
                    directions = group.setdefault('directions', {}).setdefault(name, defaultdict(Counter))
                    directions[direction][claim['status']] += 1
        inputs['withRoots' if with_roots else 'noConcreteRoot'] += 1
    return groups


def print_totals(summary):
    for group, values in sorted(summary.items()):
        print(f"{group}: {values['inputs']['admitted']}/{values['inputs']['queried']} admitted, "
              f"{values['inputs']['withRoots']} with entries. "
              f"{values['certificates']['certified']}/{values['declarations']['concrete']} certified, "
              f"{values['roots']['providerPresent']} with native leaves.")


def context(req):
    key = (req['kind'], req['path'], req.get('provider', ''))
    if req['kind'] == 'staged':
        return (*key, req['entry'], tuple(sorted(req['copies'].items())))
    return key


def verdicts(entry, client_reader, claim):
    spec = entry['specification']
    premises = [spec.get('storage', ''), *spec.get('providers', ())]
    claims = dict(specification=claim(spec['status'], premises, (client_reader, spec.get('error', ''))))
    for name, inventory in worker_inventories(spec):
        evidence = {k: v for k, v in inventory.items() if k not in ('status', 'assumptions')}
        claims[f'specification.{name}'] = claim(inventory['status'], inventory.get('assumptions', ()),
                                               [json.dumps(evidence, sort_keys=True)])
    coverage = entry['coverage']
    if 'error' in coverage:
        claims['query'] = claim('unsupported', evidence=[coverage['error']])
    for name, value in coverage.get('proofs', {}).items():
        gap = value.get('firstUnsupported') or {}
        evidence = [*value.get('theorems', []), *value.get('claims', []), gap.get('reason', '')]
        if value.get('direction'):
            evidence.append(f"direction={value['direction']}")
        claims[name] = claim(value['status'], value.get('assumptions', []), evidence)
    return claims


def snapshot(path, claim):
    contexts = {}
    syntax = {}
    modules = {}
    captures = {key: {} for key in ('composition', *CAPTURED)}
    entries = {}
    with observations(path, 'meta.json') as (meta, rows):
        for row in rows:
            ctx = context(row['input'])
            typing = row['declarationTyping']['typing']['status'] if 'local' in row else None
            contexts[ctx] = (state(row), typing)
            if g := row.get('grammar'):
                syntax[ctx] = (grammar_profile(g), g['status'])
            if module := row.get('moduleCertificate'):
                modules[ctx] = module
            for key, store in captures.items():
                if key == 'composition':
                    if key in row:
                        store[ctx] = row[key]
                    continue
                for name, record in row.get(key, {}).items():
                    store[(*ctx, name)] = record
            direct = 'Specification.check' if row['input'].get('provider') else ''
            reader = row.get('supplied', {}).get('reader', direct)
            for entry in row.get('local', []):
                if 'specification' in entry:
                    entries[(*ctx, entry['procedure'])] = verdicts(entry, reader, claim)
    return meta, contexts, entries, syntax, modules, captures


def differences(before, after):
    return [dict(context=k, before=before.get(k), after=after.get(k))
            for k in sorted(before.keys() | after.keys()) if before.get(k) != after.get(k)]


def compare(before, after):
    # Share repeated theorem observations across both runs for this comparison.
    claims = {}

    def claim(status, assumptions=(), evidence=()):
        record = status, tuple(assumptions), tuple(evidence)
        return claims.setdefault(record, record)

    a, contexts, entries, syntax, modules, captures = snapshot(before, claim)
    b, other, candidates, other_syntax, other_modules, other_captures = snapshot(after, claim)
    common = entries.keys() & candidates.keys()
    changes = defaultdict(list)
    details = defaultdict(Counter)
    missing = claim('absent')
    paired = defaultdict(lambda: defaultdict(lambda: dict(before=Counter(), after=Counter())))
    for key in sorted(common):
        old, new = entries[key], candidates[key]
        for name in old.keys() | new.keys():
            left, was_assumed, was_shown = old.get(name, missing)
            right, now_assumed, now_shown = new.get(name, missing)
            counts = paired[key[0]][name]
            counts['before'][left] += 1
            counts['after'][right] += 1
            if left != right:
                changes[(key[0], name, left, right)].append(key[1:])
            elif (was_assumed, was_shown) != (now_assumed, now_shown):
                counts = details[(key[0], name, left)]
                counts['assumptions'] += was_assumed != now_assumed
                counts['evidence'] += was_shown != now_shown
    return dict(
        before=a, after=b,
        pairedEntries=dict(Counter(k[0] for k in common)),
        pairedClaims={k: dict(sorted(v.items())) for k, v in sorted(paired.items())},
        contextChanges=differences(contexts, other),
        compositionChanges=differences(captures['composition'], other_captures['composition']),
        grammarChanges=differences(syntax, other_syntax),
        moduleChanges=differences(modules, other_modules),
        **{label: differences(captures[key], other_captures[key]) for key, label in CAPTURED.items()},
        addedEntries=sorted(candidates.keys() - entries.keys()),
        removedEntries=sorted(entries.keys() - candidates.keys()),
        statusChanges=[dict(kind=k, claim=name, before=l, after=r, count=len(rows), entries=rows)
                       for (k, name, l, r), rows in sorted(changes.items())],
        sameStatusChangedDetails=[dict(kind=k, claim=name, status=s, **counts)
                                  for (k, name, s), counts in sorted(details.items())])


def source_paths(archives):
    """Count each surveyed file once across its different admission contexts."""
    tracked = set()
    admitted = set()
    eligible = set()
    certified = set()
    steps = []
    for archive in archives:
        with observations(archive) as (_, rows):
            for row in rows:
                job = row['input']
                kind = job['kind']
                path = Path(job['source'] if kind == 'fixture' else job['path'])
                if kind == 'file':
                    tracked.add(path)
                if state(row) != 'admitted' or kind == 'forwarding':
                    continue
                if kind != 'package':
                    admitted.add(path)
                for d in row['local']:
                    if kind == 'package':
                        # Package locations use the manifest's module label and relative path.
                        filename = d['location'].partition(':')[0].partition('/')[2]
                        if not filename:  # Generated sites like <mutslice.exchange> have no file.
                            continue
                        origin = path.parent / filename
                    else:
                        origin = path
                    admitted.add(origin)
                    if spec := d.get('specification'):
                        eligible.add(origin)
                        if spec['status'] == 'certified':
                            certified.add(origin)
        steps.append(dict(archive=archive.name, tracked=len(tracked), admitted=len(tracked & admitted),
                          eligible=len(tracked & eligible), certified=len(tracked & certified)))
    return dict(steps=steps, unavailable=sorted(map(str, tracked - admitted)),
                noEntries=sorted(map(str, (tracked & admitted) - eligible)),
                noCertificate=sorted(map(str, (tracked & eligible) - certified)))
