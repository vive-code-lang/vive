"""Summarize a retained N07 study state without importing the measured code."""
import argparse
import json
from pathlib import Path
from statistics import median, quantiles


def read(path):
    return json.loads(path.read_bytes())


def require(ok, message):
    if not ok:
        raise ValueError(message)


def summary(values):
    quarters = quantiles(values, n=4, method='inclusive')
    return dict(median=median(values), q1=quarters[0], q3=quarters[2])


def analyze(state):
    out=state/'measurement'
    env=read(out/'environment.json')
    data=read(state/'inputs.json')
    rows=[json.loads(line) for line in (out/'samples.jsonl').read_text().splitlines()]
    expected=[]
    for block in range(24):
        for place, inside in enumerate((True,False) if block%2==0 else (False,True)):
            modes=('full','snapshot') if (block//2+place)%2==0 else ('snapshot','full')
            expected.extend((block,inside,mode) for mode in modes)
    require([(r['block'],r['inside'],r['mode']) for r in rows]==expected,'incomplete or reordered blocks')
    for r in rows:
        require(type(r['block']) is int and type(r['inside']) is bool and
                all(type(r[k]) is int and r[k] > 0 for k in ('guard_ns','terminal_ns','child_wall_ns','peak_rss_bytes')),
                'invalid sample measurements')
        rev,status=r['git']
        require(rev['argv']==['/usr/bin/git','rev-parse','HEAD'] and rev['stdout']==data['producer']+'\n',
                'wrong source or revision command')
        require(status['argv']==['/usr/bin/git','status','--porcelain','--untracked-files=all'] and status['stdout']=='',
                'wrong status command or dirty sample')
        native=(out/r['native_report']).read_text()
        rss=(int(next(line.split()[0] for line in native.splitlines() if 'maximum resident set size' in line))
             if env['meter_flags']==['-l'] else int(native.strip())*1024)
        require(rss==r['peak_rss_bytes'] and sum(g['ns'] for g in r['git'])<=r['guard_ns']<=r['child_wall_ns'],
                'meter or sampled scope differs')
    index={(r['block'],r['inside'],r['mode']):r for r in rows}
    metrics=dict(guard_ms=lambda r:r['guard_ns']/1e6,status_ms=lambda r:r['git'][1]['ns']/1e6,
                 peak_rss_mib=lambda r:r['peak_rss_bytes']/2**20,terminal_ms=lambda r:r['terminal_ns']/1e6,
                 artifact_enroll_ms=lambda r:sum(r['artifact_enrollment_ns'][k] for k in ('artifact','build_record'))/1e6)
    cells={}
    for inside in (True,False):
        for mode in ('full','snapshot'):
            label=('inside' if inside else 'outside')+'-'+mode
            group=[index[i,inside,mode] for i in range(24)]
            obs=read(out/f'observed-{int(inside)}-{mode}.json')
            cells[label]={k:summary([f(r) for r in group]) for k,f in metrics.items()}
            cells[label]['guard_logical_bytes']=sum(obs['logical_bytes'].values())
            cells[label]['opened_or_checked_regular_paths']=len(obs['reads'])
            cells[label]['regular_checks']=sum(obs['reads'].values())
    paired={}
    for a,b in [((True,'full'),(False,'full')),((True,'snapshot'),(False,'snapshot')),
                ((True,'full'),(True,'snapshot')),((False,'full'),(False,'snapshot'))]:
        name=lambda c:('inside' if c[0] else 'outside')+'-'+c[1]
        paired[name(b)+' minus '+name(a)]={key:summary([fn(index[i,*b])-fn(index[i,*a]) for i in range(24)])
                                          for key,fn in metrics.items()}
    controls=read(state/'controls.json')
    require([c['placement'] for c in controls]==['outside','inside'],'incomplete mutation placements')
    maps=[]
    common_cases={'surface/compiler/authored_sites.py','core/std/structural_keys.vive',
                  'surface/compiler/n07_unknown_helper.py','core/n07_shadow.h',
                  'docs/research/results/host-source-tools/n07-unlisted.json','MM','AD',
                  'ignored-namespace','bootstrap','provider-body','equal-provider-retarget',
                  'equal-elf-new-inode','owner-byte','ignored-unselected-product','writable-mapping'}
    for layout in controls:
        tests=layout['cases']
        expected_cases=common_cases | ({'outside-receipt-only'} if layout['placement']=='outside' else set())
        require(len(tests)==len(expected_cases) and {t['case'] for t in tests}==expected_cases,
                'incomplete mutation cases')
        for test in tests:
            require(all(v['accepted'] is True for v in test['recovery'].values()),'failed fresh recovery')
            if test['case']=='writable-mapping':
                same=test['identity_before']==test['identity_after']
                require(test['observations']['full']['accepted'] is False and test['observations']['snapshot']['accepted'] is same
                        and test['injected_constant_stamp']['accepted'] is True and test['terminal']=='changed terminal artifact: build_record',
                        'mapped-byte decision differs')
                maps.append(dict(placement=layout['placement'],stable_stamp=same))
            else:
                accept=test['case'] in ('ignored-unselected-product','outside-receipt-only')
                require(all(v['accepted'] is accept for v in test['observations'].values()),'unexpected mutation decision')
                if test['case'] in ('MM','AD'):
                    require(all(v['git'][-1].startswith(test['case']+' ') for v in test['observations'].values())
                            and test['diagnostic']['returncode']==0,'staged/working-tree control differs')
    return dict(cpu=env['cpu'],host=env['host'],runtime=env['runtime'],study=env['study_revision'],
                producer=data['producer'],samples=len(rows),cells=cells,paired=paired,mappings=maps)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('state',type=Path)
    print(json.dumps(analyze(p.parse_args().state),indent=2))
