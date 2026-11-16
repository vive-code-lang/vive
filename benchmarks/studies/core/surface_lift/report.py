"""Apply the native gate and count the complete authoring cost of the selected source."""
import argparse
import collections
import json
import math
import re
import statistics
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[4]))
from benchmarks.studies.core.surface_lift.qualify import BASE, PROC, ROOT, git


def median_upper(trials):
    """One-sided, distribution-free 95% upper bound on the paired median time ratio."""
    ratios = sorted(surface/core for core,surface in trials)
    n = len(ratios)
    rank = next(i for i in range(1,n+1) if sum(math.comb(n,k) for k in range(i)) >= .95*2**n)
    return ratios[rank-1]


def key(r):
    return r['path'],r['name']


def run_evidence(run):
    return dict(identical=run['identical'], mismatch=run['mismatch'],
                observations=run['observations'], instruction_bytes=run['text_bytes'],
                median={k:statistics.median(b/a for a,b in t) for k,t in run['runtime'].items()},
                upper95={k:median_upper(t) for k,t in run['runtime'].items()})


def decisions(reports, repeats):
    indexed = [{key(r):r for r in report['cases']} for report in reports]
    if not all(x.keys()==indexed[0].keys() for x in indexed):
        raise ValueError('screened candidate sets differ across hosts')
    confirmations = [{key(r):r for r in report['cases']} for report in repeats]
    output = []
    for path,name in indexed[0]:
        evidence = {}
        for report, rows in zip([*reports,*repeats],[*indexed,*confirmations]):
            r=rows.get((path,name))
            if r is not None:
                by_host=evidence.setdefault(report['cpu'],[])
                by_host.append(run_evidence(r))
        exact=all(r[0]['identical'] for r in evidence.values())
        passed=all(not x['mismatch'] and (x['identical'] or len(x['upper95'])==2 and max(x['upper95'].values())<=1)
                   for runs in evidence.values() for x in runs)
        confirmed=all(runs[0]['identical'] or len(runs)>1 for runs in evidence.values())
        output.append(dict(path=path,name=name,accepted=passed and confirmed,identical=exact,hosts=evidence))
    return output


def production_paths():
    paths = git('ls-files','core/std/*.vive','ports/ffmpeg/**/*.vive','ports/ffmpeg/*.vive','ports/defradb/**/*.vive','ports/defradb/*.vive').splitlines()
    ignored = {'test','tests','fixtures','results','bench','upstream','authoring'}
    return [p for p in paths if not set(Path(p).parts)&ignored]


def inventory(decisions):
    screened={key(r):r['accepted'] for r in decisions}
    counts=collections.Counter()
    paths=production_paths()
    blocks=re.compile(r'^(?:(?:private|policy) )?proc (\S+)([^\n]*)\n(.*?)^end[ \t]*$',re.M|re.S)
    for path in paths:
        for name,header,body in blocks.findall((ROOT/path).read_text()):
            frame=header.partition(' in ')[2].partition(' ok ')[0]
            slots=[s for s in frame.split() if s!='val']
            kinds=[s.partition(':')[2] for s in slots]
            outputs=sum(s.partition(':')[0].endswith('?') for s in slots)
            if (path,name) in screened:
                family='lifted' if screened[path,name] else 'qualified candidate retained in Core'
            elif not frame or any(t not in ('word','bytes','mutbytes','span') for t in kinds):
                family='typed, generic or non-simple frame'
            elif outputs>1:
                family='multiple fresh outputs'
            elif outputs==0:
                family='no fresh result'
            elif 'mutbytes' in kinds or sum(t in ('bytes','span') for t in kinds)>1:
                family='one output with mutable or multiple views'
            elif re.search(r'\bcall\s',body):
                family='one output with calls'
            else:
                family='one output without calls'
            counts[family]+=1
    return dict(files=len(paths),procedures=sum(counts.values()),families=counts)


def tokens(base, counts):
    import tiktoken
    encoding=tiktoken.get_encoding('o200k_base')
    def count(text):
        return len(encoding.encode_ordinary(text))
    def totals():
        return {k:[0,0] for k in ('bodies','framed_procedures','containing_files')}
    areas=collections.defaultdict(totals)
    wanted={key(r) for r in counts if r['accepted']}
    files={}
    for r in counts:
        if r['accepted']:
            files.setdefault(r['path'],set()).add(r['name'])
    by_name={}
    for path,names in files.items():
        core=git('show',f'{base}:{path}')
        surface=(ROOT/path).read_text()
        totals_for=areas['/'.join(path.split('/')[:2])]
        for i,text in enumerate((core,surface)):
            totals_for['containing_files'][i]+=count(text)
            found=set()
            for proc in PROC.finditer(text):
                if proc[2] not in names:
                    continue
                found.add(proc[2])
                marked=proc[3].startswith('surface ')
                if marked!=bool(i):
                    raise ValueError(f'{path}:{proc[2]} does not match the selected source language')
                body='\n'.join(proc[3].splitlines()[1:-1])+'\n' if marked else proc[3]
                body_count,framed_count=count(body),count(proc[0]+'\n')
                totals_for['bodies'][i]+=body_count
                totals_for['framed_procedures'][i]+=framed_count
                by_name.setdefault((path,proc[2]),[]).append(dict(body=body_count,framed=framed_count))
            if names!=found:
                raise ValueError(f'{path}: missing {names-found}')
    totals_all={k:[sum(area[k][i] for area in areas.values()) for i in range(2)] for k in totals()}
    regions=collections.Counter('/'.join(p.split('/')[:2]) for p,n in wanted)
    return dict(encoding=encoding.name,tokenizer_version=tiktoken.__version__,by_area=areas,total=totals_all,
                procedures_by_area=regions,changed_files=len(files),
                procedures=[dict(path=p,name=n,core=v[0],surface=v[1]) for (p,n),v in by_name.items()])


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--screen',nargs='+',required=True,type=Path)
    p.add_argument('--repeat',nargs='+',required=True,type=Path)
    p.add_argument('--output',required=True,type=Path)
    p.add_argument('--base',default=BASE)
    p.add_argument('--tokens',action='store_true')
    p.add_argument('--caller-attribution',type=Path,help='single-procedure substitutions that changed a slower compiled caller')
    a=p.parse_args()
    def read(files):
        by_cpu={}
        for f in files:
            report=json.loads(f.read_text())
            cpu=report['cpu']
            if cpu not in by_cpu:
                by_cpu[cpu]=dict(cpu=cpu,cases=[])
            by_cpu[cpu]['cases'].extend(report['cases'])
        for report in by_cpu.values():
            cases=report['cases']
            if len({key(r) for r in cases})!=len(cases):
                raise ValueError(f'duplicate case on {report["cpu"]}')
        return list(by_cpu.values())
    rows=decisions(read(a.screen),read(a.repeat))
    if a.caller_attribution:
        by_candidate=collections.defaultdict(list)
        for entry in json.loads(a.caller_attribution.read_text()):
            if entry['changed']:
                by_candidate[tuple(entry['candidate'])].append(entry['caller'])
        for row in rows:
            if key(row) in by_candidate:
                row.update(accepted=False,held_for_callers=by_candidate[key(row)])
    data=dict(base=git('rev-parse',a.base).strip(),revision=git('rev-parse','HEAD').strip(),cases=rows)
    if a.tokens:
        data['tokens']=tokens(a.base,rows)
        data['inventory']=inventory(rows)
    a.output.write_text(json.dumps(data,indent=2)+'\n')
    print(f'{sum(r["accepted"] for r in rows)}/{len(rows)} accepted, {sum(r["accepted"] and r["identical"] for r in rows)} byte-identical on every host')


if __name__=='__main__':
    main()
