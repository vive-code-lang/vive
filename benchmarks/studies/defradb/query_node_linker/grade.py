"""Check independent query outcomes and reduce complete five-process groups."""
from collections import defaultdict
from functools import cache
import statistics

from products import ARMS

PHASES = ('fresh','initialized')
CONTRASTS = (('plugin-bitcode','plugin-native'),('plugin-bitcode','plugin-scalar'),
             ('ordinary','scalar'),('plugin-native','ordinary'),('plugin-scalar','scalar'))
REVIEWER_CONTRASTS = (('ordinary','scalar'),('plugin-bitcode','plugin-native'),('plugin-bitcode','scalar'),
                      ('plugin-native','plugin-scalar'),('plugin-scalar','scalar'))


@cache
def expected(check, case, phase, repetitions):
    spec = check.CASES[case]
    one = check.expected_digest(spec)
    digest = 0
    for _ in range(repetitions):
        digest = (((digest << 7) | (digest >> 57)) + one) & check.MASK
    return dict(eligible_child_rows=check.CHILD_ROWS[case], fixture_rows=check.CHILD_ROWS[case]+int(case in check.INDEXED_CASES),
                rows_total=(spec[1]-spec[0])*repetitions, next_calls_last=spec[2], digest=digest, requested=repetitions,
                attempted=repetitions, completed=repetitions, initialized_outside_timing=repetitions if phase=='initialized' else 0,
                timed_intervals=(repetitions+1023)//1024, batch_limit=1024, error=None, failure_stage=None,
                allocations=None, child_polls=None, observation=None)


def qualify(check, observations):
    allocations = defaultdict(dict)
    for record in observations:
        row = record['result']
        audit = record['mode'] == 'audit'
        if audit:
            values = row['allocations']
            if len(values) != 4 or any(type(n) is not int or n<0 for n in values):
                raise ValueError(f"{record['arm']} {row['case']}: invalid allocation ledger")
            allocations[(row['case'],row['phase'])][record['arm']] = values
        oracle = check.validate_result({**row,'allocations':None} if audit else row, row['case'], row['phase'],
                                       'trace' if record['mode']=='trace' else 'normal')
        if not oracle['passed']:
            raise ValueError((record['arm'],record['mode'],oracle))
    return [{'case':case,'phase':phase,'arms':arms,'equal':len({tuple(v) for v in arms.values()})==1}
            for (case,phase),arms in allocations.items()]


def distribution(values):
    q1, median, q3 = statistics.quantiles(values,n=4,method='inclusive')
    return dict(n=len(values),min=min(values),q1=q1,median=median,q3=q3,max=max(values))


def compare(plan, records, check, cpu=None, arms=ARMS, contrasts=CONTRASTS, reviewer_contrasts=REVIEWER_CONTRASTS):
    if len(records) != len(plan)*len(arms):
        raise ValueError('The recorded process count does not match the plan.')
    cells = defaultdict(list)
    for index, group in enumerate(plan):
        measured = {}
        for position, arm in enumerate(group['arms']):
            record = records[index*len(arms)+position]
            result = record['result']
            key = (record['block'],record['position'],record['arm'],result['case'],result['phase'])
            if key != (group['block'],position,arm,group['case'],group['phase']) or record['exit'] != 0:
                raise ValueError(f'Unmatched process at group {index}, position {position}')
            if cpu is not None and record['affinity'] != [cpu]:
                raise ValueError(f'Child {record["pid"]} ran outside the selected CPU.')
            repetitions = group['repetitions']
            oracle = expected(check,group['case'],group['phase'],repetitions)
            if any(result.get(k)!=v for k,v in oracle.items()):
                raise ValueError((arm,group['case'],group['phase'],'query observation differs'))
            measured[arm] = {axis:result[axis]/repetitions for axis in ('elapsed_ns','cpu_ns')}
        cells[group['case'],group['phase']].append((group['block'],measured))
    absolute, paired, reviewer = [], [], []
    for (case,phase), groups in cells.items():
        cycles = [('all',groups)]
        if len(groups) == 30:
            cycles += [(str(cycle),[(block,arms) for block,arms in groups if block//10==cycle]) for cycle in range(3)]
        for axis in ('elapsed_ns','cpu_ns'):
            for arm in arms:
                absolute.append(dict(case=case,phase=phase,axis=axis,arm=arm,
                                     ns_per_query=distribution([arms[arm][axis] for _,arms in groups])))
            for cycle, samples in cycles:
                comparisons = dict.fromkeys((*contrasts,*reviewer_contrasts)) if cycle=='all' else reviewer_contrasts
                for numerator,denominator in comparisons:
                    values = [(arms[numerator][axis],arms[denominator][axis]) for _,arms in samples]
                    row = dict(case=case,phase=phase,axis=axis,cycle=cycle,numerator=numerator,denominator=denominator,
                               ratio=distribution([a/b for a,b in values]),delta_ns=distribution([a-b for a,b in values]))
                    if cycle=='all' and (numerator,denominator) in contrasts:
                        paired.append(row)
                    if (numerator,denominator) in reviewer_contrasts:
                        reviewer.append(row)
    return dict(groups=len(plan),children=len(records),absolute=absolute,paired=paired,reviewer_paired=reviewer)
