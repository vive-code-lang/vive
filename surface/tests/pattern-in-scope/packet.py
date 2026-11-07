"""Pure frozen-literal grouping and exact bounded actor labels; no Source imports."""
from copy import deepcopy

BASE = '6e5e919bb606f3e077a5bf39064daff8a24f441d'
ADDITIONS = 'e7a1f0930b4b80114d247baf059f9fe0b2097466'
HERE = 'surface/tests/pattern-in-scope/'


def groups(base, api, additions, additive_api, same, need, codec):
    same([x['id'].split('-')[0] for x in base['cases']], ['S%02d'%i for i in range(1,17)], 'base16 inventory')
    need(len(additions['cases']) == 20 and len(additions['shapes']) == 7, 'additive20/7 inventory')
    need(len({x['id'] for x in additions['cases']}) == 20, 'duplicate additive history')
    shapes = {s['id']: s for s in additions['shapes']}
    apis = {s['shape']: s for s in additive_api['shapes']}
    need(len(shapes) == 7, 'additive source shape inventory')
    need(len(additive_api['shapes']) == len(apis) == 7, 'additive API shape inventory')
    same(sorted(shapes), sorted(apis), 'incomplete additive API shapes')
    result = []
    for cohort, packet, treatments in [('base', base, ('pattern','match','helper')),
                                       ('additive', additions, ('pattern','match'))]:
        for policy in ('keep','replace'):
            for treatment in treatments:
                buckets = {}
                for offered in packet['cases']:
                    need(type(offered['inputs']) is list and len(offered['inputs']) == 1 and
                         all(type(n) is int and 0 <= n < 2**64 for n in offered['inputs']), 'public input word/arity')
                    shape = offered.get('shape')
                    source = (base['sources'][treatment][policy] if cohort == 'base'
                              else shapes[shape]['sources'][policy][treatment])
                    expected = deepcopy(offered['expected'][policy])
                    native = expected['native']
                    row = dict(id=cohort+'/'+offered['id']+'/'+policy,
                        classification=offered['classification'], inputs=deepcopy(offered['inputs']),
                        provider_kind='reader', provider=deepcopy(offered['provider']),
                        result=expected['answer'], events=native['events'],
                        custody={k:native[k] for k in ('acquisitions','read_attempts','close_attempts','finalizations','live')},
                        literal_reference=expected['reference'],literal_native=native,
                        literal_native_arguments=deepcopy(offered['native_arguments']))
                    same(codec.reference_literal(row,'result'),row['literal_reference'],'frozen Reference/Result2 inconsistency')
                    same(codec.native_literal(row,'result'),native,'frozen complete physical/Result2 inconsistency')
                    same(codec.native_arguments(row),row['literal_native_arguments'],'frozen raw observer arguments differ')
                    buckets.setdefault((source,offered['entry'],shape),[]).append(row)
                for (source,entry,shape),rows in buckets.items():
                    literal = api if cohort == 'base' else apis[shape]
                    result.append(dict(cohort=cohort,fixture_git=BASE if cohort=='base' else ADDITIONS,
                        source=source,entry=entry,shape=shape,profile='reader',policy=policy,treatment=treatment,
                        check_literal=deepcopy(api['check_literals'][treatment] if cohort=='base' else literal['check_literal']),
                        full_api=deepcopy(literal['full']),selected_api=deepcopy(literal['selected'][entry] if cohort=='base' else literal['selected']),
                        rows=rows))
    same([len(result),len({x['source'] for x in result}),sum(len(x['rows']) for x in result)],
         [40,34,176], 'runtime Source/group/history inventory')
    return result


def refusals(packet, admissions, variant):
    if [r['id'].split('-')[0] for r in packet['cases']] != ['R%02d'%i for i in range(1,11)]:
        raise ValueError('refusal neighbor inventory')
    if [r['id'].split('-')[0] for r in admissions['cases']] != ['A01','A02','A03']:
        raise ValueError('admission neighbor inventory')
    result = [dict(row,profile=row.get('provider','reader')) for row in packet['cases']
              if variant or row['id'] != 'R07-real-VariantCall']
    for row in admissions['cases']:
        for policy in ('keep','replace'):
            result.append(dict(id=row['id']+'-'+policy,source=row['sources'][policy],
                               expected=deepcopy(row['expected']),profile='reader'))
    return result


def actor_labels(groups, refusal_rows, variant):
    profiles = ['reader'] + (['variant'] if variant else [])
    labels = [f'provider-{p}-{a}' for p in profiles for a in ('check','snapshot')]
    labels.extend('admission-'+r['id'] for r in refusal_rows)
    seen = set()
    for i,g in enumerate(groups,1):
        if g['source'] not in seen:
            labels.extend(['source-'+str(i)+'-check','source-'+str(i)+'-full-api'])
            seen.add(g['source'])
        labels.append('source-'+str(i)+'-selected-api')
        for style in ('inline','shared'):
            unit = 'unit-%02d-%s'%(i,style)
            labels.extend(unit+'-'+x for x in ('emit','check','snapshot'))
            for n in range(1,len(g['rows'])+1):
                prefix = unit+'-Reference-'+str(n)
                labels.extend([prefix+'-reader-check',prefix+'-client-check',prefix])
            labels.extend(unit+'-denial-'+x for x in ('missing','Source','importing'))
            labels.append(unit+'-export')
            for mode in ('O0','O2'):
                labels.append(unit+'-'+mode+'-build')
                labels.extend(unit+'-'+mode+'-'+str(n) for n in range(1,len(g['rows'])+1))
    labels.extend(f'provider-{p}-final-{a}' for p in profiles for a in ('check','snapshot'))
    return labels
