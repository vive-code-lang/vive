#!/usr/bin/env python3
"""Regrade the registered image clock groups from the two original FFmpeg distributions."""
import argparse
from collections import defaultdict
import gzip
import json
from math import isclose
from pathlib import Path
from statistics import median

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
DEFAULT = ROOT/'benchmarks/results/2026-11-02-history/evidence/ffmpeg/registered-images/original-clocks.json.gz'


def work_groups(table):
    data = table['data']
    if table['kind'] == 'paired':
        for row in data['groups']:
            name = next(row[key] for key in ('kind','work','input','route') if key in row)
            actors = next(row[key] for key in ('arms','actors','ns') if key in row)
            clocks = {arm:(values['ns'] if isinstance(values,dict) else values) for arm,values in actors.items()}
            values = list(actors.values())
            if isinstance(values[0],dict):
                for field in ('bytes','guard','calls','n'):
                    if field in values[0] and len({item[field] for item in values}) != 1:
                        raise ValueError(f'{table["member"]} {name} differs on {field}')
            if 'ratio' in row and not isclose(row['ratio'],clocks['vive']/clocks['c-fix']):
                raise ValueError(f'{table["member"]} {name} has a stale paired ratio')
            yield name, clocks
        return
    for name,entry in data.items():
        if table['kind']=='xwd-cross':
            if len(set(entry['addresses'])) != 4 or entry['calls'] <= 0:
                raise ValueError(f'{name} has an invalid descriptor or call count')
            for group,clocks in entry['groups'].items():
                if len(set(entry['guards'][group])) != 1:
                    raise ValueError(f'{name} descriptor outputs disagree in group {group}')
                yield name,clocks
        else:
            for sample in entry['groups'] if isinstance(entry,dict) else entry:
                if table['kind']=='xwd-initial':
                    if len({tuple(values[1:]) for values in sample.values()}) != 1:
                        raise ValueError(f'{name} separate-product outputs disagree')
                    yield name,{arm:values[0] for arm,values in sample.items()}
                else:
                    yield name,sample


def grade(table):
    if 'alias_of' in table:
        return {'origin':table['origin'],'original_bundle':table['original_bundle'],'member':table['member'],
                'alias_of':table['alias_of'],'groups':0,'arm_samples':0,'verified_paired_medians':0}
    ratios = defaultdict(list)
    arms = 0
    groups = 0
    for name,clocks in work_groups(table):
        if any(value <= 0 for value in clocks.values()):
            raise ValueError(f'{table["member"]} {name} has a nonpositive clock')
        groups += 1
        arms += len(clocks)
        if 'vive' in clocks and 'c-fix' in clocks:
            ratios[name].append(clocks['vive']/clocks['c-fix'])
    checked = 0
    for name,values in ratios.items():
        summary = table['data'].get('summary',{}).get(name,{})
        if 'paired' in summary:
            if not isclose(median(values),summary['paired']):
                raise ValueError(f'{table["member"]} {name} has a stale group median')
            checked += 1
    return {'origin':table['origin'],'original_bundle':table['original_bundle'],'member':table['member'],
            'groups':groups,'arm_samples':arms,'verified_paired_medians':checked}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive',type=Path,default=DEFAULT)
    parser.add_argument('--study',help='one ffmpeg-port study ID')
    args=parser.parse_args()
    with gzip.open(args.archive,'rt') as source:
        tables=json.load(source)
    result=defaultdict(list)
    for table in tables:
        if args.study is None or args.study==table['study']:
            result[table['study']].append(grade(table))
    if not result:
        parser.error('unknown study '+str(args.study))
    print(json.dumps(result,indent=2))


if __name__ == '__main__':
    main()
