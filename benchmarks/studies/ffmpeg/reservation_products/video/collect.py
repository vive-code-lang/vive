#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Retain raw paired video clocks and reproduce each per-job median."""
import argparse
import gzip
import json
from pathlib import Path
from statistics import median


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--reports',type=Path,required=True);p.add_argument('--out',type=Path,required=True);p.add_argument('families',nargs='+');a=p.parse_args();a.out.mkdir(parents=True,exist_ok=True);totals={'families':len(a.families),'cohorts':0,'jobs':0,'observations':0,'admitted_groups':0,'rejected_groups':0};summaries={}
    for family in a.families:
        reports=[json.loads((a.reports/seed/family/'report.json').read_text()) for seed in ('8911','31891')];summaries[family]={}
        for record in reports:
            totals['cohorts']+=1;totals['jobs']+=len(record['jobs']);cells=[]
            for job in record['jobs']:
                groups=[g for g in job['groups'] if g['accepted']];totals['admitted_groups']+=len(groups);totals['rejected_groups']+=len(job['groups'])-len(groups);totals['observations']+=sum(len(g['samples']) for g in groups)
                arms=list(job['qualification']);reference='repaired' if 'repaired' in arms else 'stock' if 'stock' in arms else arms[0];metric='operation_ns' if 'operation_ns' in next(iter(groups[0]['samples'].values())) else 'wall_ns';medians={arm:median(g['samples'][arm][metric] for g in groups) for arm in arms};ratios={arm:median(g['samples'][arm][metric]/g['samples'][reference][metric] for g in groups) for arm in arms};cells.append({'job':job['job'],'units':job['units'],'unit':job['unit'],'metric':metric,'reference':reference,'median_ns':medians,'paired_ratio':ratios,'groups':len(groups)})
            summaries[family][str(record['seed'])]=cells
        (a.out/(family+'.json.gz')).write_bytes(gzip.compress(json.dumps(reports,separators=(',',':')).encode(),9,mtime=0))
    (a.out/'paired.json.gz').write_bytes(gzip.compress(json.dumps(summaries,separators=(',',':')).encode(),9,mtime=0));(a.out/'snapshot.json').write_text(json.dumps(totals,indent=2)+'\n');print(totals)


if __name__=='__main__':main()
