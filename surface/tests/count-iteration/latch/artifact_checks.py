#!/usr/bin/env python3
"""Read-only actual-baseline classification + synthetic artifact corruptions.

No compiler, target or producer module imports. Synthetic after-text is solely
an in-memory comparator test; it is not an actual optimized compiler product.
"""
import argparse
from copy import deepcopy
import importlib.util
import json
from pathlib import Path
import subprocess
HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('_for_latch_artifact_comparator',HERE/'compare.py')
m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
ROOT=HERE.parents[3]
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("--baseline-report",type=Path,required=True)
args=parser.parse_args()
FREEZE='352bc8e73f4b534e47fd8f2cbcdb916f50dc438b'
REPORT=args.baseline_report
r=m.decode(REPORT.read_text());m.require(r['status']=='passed-finite-normal-for-latch-25-inline-shared' and r['first_failure'] is None,'baseline is not complete')
files={f['path']:f for f in r['files']};outputs=[];products={}
for f in r['files']:
    if f['role']!='fresh-Surface-emission':continue
    unit=f['unit'];mp=f['path'].replace('generated.vive','source-map.json');mapping=m.decode(files[mp]['text'])
    source_path='surface/tests/count-iteration/latch/'+mapping['source']
    source=subprocess.run(['git','show',FREEZE+':'+source_path],cwd=ROOT,capture_output=True,check=True).stdout.decode()
    m.same(files['$RUN_ROOT/inputs/'+mapping['source']]['text'],source,'retained Source differs from freeze')
    sites=m.classify(f['text'],mapping,source);removed={s['guard_line'] for s in sites}
    lines=f['text'].splitlines(keepends=True)
    after=''.join(line for i,line in enumerate(lines,1) if i not in removed)
    after_map=deepcopy(mapping);after_map['mappings']=[dict(row,core_line=row['core_line']-sum(n<row['core_line'] for n in removed)) for row in mapping['mappings'] if row['core_line'] not in removed]
    result=m.compare_artifacts(f['text'],mapping,after,after_map,source)
    outputs.append(dict(unit=unit,classified_latches=len(sites),guard_lines=sorted(removed)))
    products[unit]=(f['text'],mapping,after,after_map,source,sites)
m.require(len(products)==32,'missing actual baseline products')
rejected=[]
def reject(ident,item,after,after_map):
    try:m.compare_artifacts(item[0],item[1],after,after_map,item[4])
    except m.Unsupported as exc:rejected.append(dict(id=ident,status='rejected',reason=str(exc)))
    else:raise RuntimeError('artifact corruption accepted: '+ident)
def remove_extra(item,line):
    # The candidate already excludes latch guards; map the additional baseline line.
    removed={s['guard_line'] for s in item[5]}|{line}
    lines=item[0].splitlines(keepends=True);value=''.join(t for i,t in enumerate(lines,1) if i not in removed)
    mp=deepcopy(item[1]);mp['mappings']=[dict(row,core_line=row['core_line']-sum(n<row['core_line'] for n in removed)) for row in item[1]['mappings'] if row['core_line'] not in removed]
    return value,mp
# Endpoint captured bound guard: exact known preheader coordinate.
item=products['inline-plain'];value,mp=remove_extra(item,item[5][0]['header_line']-3);reject('remove-endpoint-bound-guard',item,value,mp)
# Real checked copy/shadow/provider body guards, not arbitrary lines in a synthetic graph.
for needle,label in [('copy_guard','copy'),('shadow_guard','shadow'),('writeback','provider')]:
    matches=[(k,v) for k,v in products.items() if k.startswith('inline-') and needle in k]
    m.require(len(matches)==1,'ambiguous requested corruption unit '+needle)
    _,item=matches[0];site=item[5][0];lines=item[0].splitlines()
    candidates=[i for i in range(site['header_line']+2,site['add_line']) if lines[i-1].strip().startswith('le ') and i not in {s['guard_line'] for s in item[5]}]
    m.require(candidates,'real body guard missing '+needle)
    value,mp=remove_extra(item,candidates[0]);reject('remove-'+label+'-guard',item,value,mp)
item=products['inline-plain'];site=item[5][0]
after_lines=item[2].splitlines(keepends=True)
# Existing after-line position for baseline add/backedge.
removed={s['guard_line'] for s in item[5]}
add=site['add_line']-sum(n<site['add_line'] for n in removed)-1
bad=list(after_lines);m.require(bad[add].rstrip().endswith(' 1'),'unexpected unit step');bad[add]=bad[add].rstrip()[:-1]+'2\n';reject('stride-two',item,''.join(bad),item[3])
back=add+1;bad=list(after_lines);bad[back],bad[back+1]=bad[back+1],bad[back];reject('move-backedge-after-done',item,''.join(bad),item[3])
reject('stale-map',item,item[2],item[1])
# Wrong slot or call ABI is also an unrelated Core edit, regardless of map adjustment.
bad=item[2].replace(site['index']+' '+site['index']+' 1',site['index']+' '+site['bound']+' 1',1);reject('wrong-add-home',item,bad,item[3])
print(json.dumps(dict(status='shadow-classification-and-synthetic-comparator-checks-passed',baseline_source=r['source_revision'],fixture_revision=FREEZE,
    actual_baseline_products=len(outputs),classified_total=sum(x['classified_latches'] for x in outputs),units=outputs,corruptions=rejected,
    limitation='After artifacts are synthetic in-memory comparator witnesses; actual optimized compiler/Core/Reference/native execution is unrun.'),indent=2,sort_keys=True))
