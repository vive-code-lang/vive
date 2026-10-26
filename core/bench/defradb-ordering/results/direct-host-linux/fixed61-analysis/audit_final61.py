"""Independent raw-pair/order-statistic audit; never runs benchmark work."""
from collections import Counter
import csv
from fractions import Fraction
from itertools import product
import json
from math import comb, isclose
from pathlib import Path

ROOT=Path(__file__).resolve().parent.parent
RAW=ROOT/'planner-inline-final61-results.json'
REPORT=ROOT/'inline-binding/paired-uncertainty-final61.json'
raw=json.loads(RAW.read_text()); report=json.loads(REPORT.read_text())
assert raw['complete'] is True and raw['repeats']==61 and raw['iterations']==5000
assert len(raw['timings'])==7320 and len(report['datasets'])==1
assert Path(report['datasets'][0]['source']).resolve()==RAW.resolve()
variants=('rust-original','rust-shortcircuit','vive-host')
expected_cells={(f'{site}-{width:02}-{shape}',mode) for site,width,shape,mode in product(('root','child'),(2,16),('forward','reverse','reject-field','reject-direction','later-candidate'),('retained-planner','fresh-planner'))}
by_key={}
for r in raw['timings']:
 key=(r['workload'],r['mode'],r['implementation'],r['repeat'])
 assert key not in by_key
 assert r['implementation'] in variants and 0<=r['repeat']<61
 assert r['elapsed_ns']>0 and r['iterations']==5000
 by_key[key]=r
assert {(r['workload'],r['mode']) for r in raw['timings']}==expected_cells
for cell in expected_cells:
 for v in variants:
  assert all((*cell,v,i) in by_key for i in range(61))
two_coverage=Fraction(sum(comb(61,j) for j in range(23,39)),2**61)
one_coverage=Fraction(sum(comb(61,j) for j in range(38)),2**61)
rows=[]
for cell in report['datasets'][0]['cells']:
 for control,c in cell['comparisons'].items():
  ratios=[]
  for i in range(61):
   a=by_key[(cell['workload'],cell['mode'],'vive-host',i)]
   b=by_key[(cell['workload'],cell['mode'],control,i)]
   ratios.append(Fraction(a['elapsed_ns']*b['iterations'],b['elapsed_ns']*a['iterations']))
  ordered=sorted(ratios)
  assert c['n_paired_repeats']==61
  assert [p['repeat'] for p in c['ordered_pairs']]==list(range(61))
  for p,r in zip(c['ordered_pairs'],ratios):assert isclose(p['ratio'],float(r),rel_tol=0,abs_tol=1e-14)
  ci=c['median_ci']; upper=c['one_sided_median_upper_bound']
  assert ci['order_statistic_ranks_1_based']==[23,39]
  assert upper['upper_order_statistic_rank_1_based']==38
  assert ci['exact_continuous_coverage_fraction']==str(two_coverage)
  assert upper['exact_continuous_coverage_fraction']==str(one_coverage)
  for value,expected in [(c['median_of_paired_ratios'],ordered[30]),(ci['lower'],ordered[22]),(ci['upper'],ordered[38]),(upper['upper'],ordered[37])]:
   assert isclose(value,float(expected),rel_tol=0,abs_tol=1e-14)
  target=cell['order_fields']==16 and cell['case']=='forward'
  assert cell['owner_bound_target']==target
  state2=state1='not_assessed_outside_owner_targets'
  if target:
   state2='supports_pointwise_conditional_bound' if ordered[38]<=Fraction(21,20) else 'contrary_to_bound' if ordered[22]>Fraction(21,20) else 'unresolved'
   state1='supports_pointwise_conditional_bound' if ordered[37]<=Fraction(21,20) else 'unresolved'
   assert c['owner_bound_assessment']['assessment']==state2
   assert c['owner_one_sided_bound_assessment']['assessment']==state1
  relative='slower_pointwise' if ordered[22]>1 else 'faster_pointwise' if ordered[38]<1 else 'unresolved_pointwise'
  rows.append({'cell':cell['workload'],'mode':cell['mode'],'control':control,'n':61,'owner_target':target,'median_ratio':float(ordered[30]),'two_sided_lower':float(ordered[22]),'two_sided_upper':float(ordered[38]),'one_sided_upper':float(ordered[37]),'two_sided_owner_assessment':state2,'one_sided_owner_assessment':state1,'relative_to_one':relative})
assert len(rows)==80
out=ROOT/'inline-binding'
with (out/'final61-audit.csv').open('w') as f:
 writer=csv.DictWriter(f,fieldnames=list(rows[0]));writer.writeheader();writer.writerows(rows)
slow=[r for r in rows if not r['owner_target'] and r['relative_to_one']=='slower_pointwise']
fast=[r for r in rows if not r['owner_target'] and r['relative_to_one']=='faster_pointwise']
summary={'raw':str(RAW),'analysis':str(REPORT),'row_count':7320,'cells':40,'comparisons':80,'repeats':61,'all_raw_pairs_and_endpoints_agree':True,'cohorts_pooled':False,'two_sided_coverage_fraction':str(two_coverage),'one_sided_coverage_fraction':str(one_coverage),'targets':[r for r in rows if r['owner_target']],'slower_secondary_pointwise':slow,'faster_secondary_pointwise':fast,'other_secondary_comparisons_retained_in_csv':True,'limits':'Pointwise unadjusted intervals conditional on independent stable repeat-level ratios; not simultaneous or unconditional under shared-host drift. Median slowdown threshold is assessed only on four owner-target cells. No new timing.'}
(out/'final61-audit.json').write_text(json.dumps(summary,indent=2)+'\n')
lines=['# Independent final61 audit','',
 'All7,320 rows form the complete40-cell matrix with three variants and61 unique repeats per variant/cell. All80 paired medians, both interval endpoints, one-sided upper bounds, ordered repeat records and target classifications agree with a direct raw-data reconstruction. No7/31 data were pooled.','',
 'The one-sided rank38 upper bounds cover at96.39112807% under the stated sampling model. Two-sided ranks23..39 cover at96.03829851%. They remain pointwise, unadjusted and conditional on independence/stability.','',
 '| Target | Mode | Control | Median | Two-sided interval | One-sided upper | 1.05 assessment: two-sided / one-sided |',
 '| --- | --- | --- | ---: | --- | ---: | --- |']
for r in rows:
 if not r['owner_target']:continue
 s=lambda x:'supported' if x=='supports_pointwise_conditional_bound' else x
 lines.append(f"| {r['cell']} | {r['mode']} | {r['control']} | {r['median_ratio']:.6f} | [{r['two_sided_lower']:.6f}, {r['two_sided_upper']:.6f}] | {r['one_sided_upper']:.6f} | {s(r['two_sided_owner_assessment'])} / {s(r['one_sided_owner_assessment'])} |")
lines += ['',
 'All requested one-sided upper bounds are below1.05. The unchanged two-sided method leaves root/retained vs short-circuit Rust unresolved because its upper endpoint is1.063589. This difference follows the separately named methods; it must not be hidden by selecting the favorable one.','',
 'The following secondary comparisons have two-sided intervals entirely above1 (slower pointwise). The1.05 owner threshold is not adjudicated on these cells:','']
for r in slow:lines.append(f"- {r['cell']}, {r['mode']}, vs {r['control']}: median{r['median_ratio']:.6f}, interval[{r['two_sided_lower']:.6f},{r['two_sided_upper']:.6f}].")
lines += ['',
 'One secondary comparison has an interval below1: root-02-reject-field/fresh vs original Rust. Every remaining secondary comparison crosses1; all are retained in final61-audit.csv. No global speed or equivalence claim follows. Shared-host drift, serial dependence and multiple comparisons remain material limitations. Sampling ended at the fixed61 repeats.']
(out/'final61-audit.md').write_text('\n'.join(lines)+'\n')
print('verified',len(rows),'comparisons;',len(summary['targets']),'targets;',len(slow),'secondary slower,',len(fast),'secondary faster; all remaining secondary intervals cross1')
