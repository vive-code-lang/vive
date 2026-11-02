import json
from pathlib import Path
from statistics import median
import sys

site = Path(__file__).resolve().parent / sys.argv[1]
def rows(name):
    return [json.loads(line) for line in (site / name).read_text().splitlines()]
raw = rows('lifetime-samples.jsonl')
groups = rows('lifetime-groups.jsonl')
protocol = json.loads((site / 'lifetime-protocol.json').read_text())
arms = tuple(protocol['modes'])
subject = 'bulk' if 'bulk' in arms else 'vive'
subjects = {}
for row in raw:
    count, inner = map(int, (site / 'intervals' / f"{row['pid']}.tsv").read_text().split())
    assert row['status'] == 0 and count == row['repeats'] and 0 < inner <= row['elapsed_ns']
    subjects[row['pid']] = {**row, 'inner_ns': inner}
summary = {}
for g in groups:
    key = '/'.join(map(str, g['case']))
    values = summary.setdefault(key, {'attempted':0, 'accepted':[]})
    values['attempted'] += 1
    current = [subjects[p] for p in g['pids']]
    assert g['accepted'] == all(p['cpu_wall'] >= .98 and p['sibling_ticks'] == 0 for p in current)
    assert [p['arm'] for p in current] == g['order']
    if g['accepted']:
        values['accepted'].append(current)
result = {}
for key, values in summary.items():
    accepted = values['accepted']
    obs = {'attempted':values['attempted'], 'admitted':len(accepted), 'orders':len({tuple(p['arm'] for p in row) for row in accepted})}
    for source, field in [('lifetime_us', 'elapsed_ns'), ('clear_us', 'inner_ns')]:
        values_by_group = [{p['arm']:p[field] / p['repeats'] / 1000 for p in group} for group in accepted]
        if values_by_group:
            obs[source] = {k:median(row[k] for row in values_by_group) for k in arms}
            for other in arms:
                if other != subject:
                    obs[source][subject + '/' + other] = median(row[subject] / row[other] for row in values_by_group)
    result[key] = obs
counts = dict(children=len(raw), unique_pids=len(subjects), pilots=sum(row['phase']=='pilot' for row in raw),
              brackets=sum(row['repeats'] for row in raw), attempted=len(groups), accepted=sum(row['accepted'] for row in groups))
assert len(subjects) == len(raw)
(site / 'grade.json').write_text(json.dumps({'counts':counts, 'cells':result}, indent=2)+'\n')
print(json.dumps(counts))
