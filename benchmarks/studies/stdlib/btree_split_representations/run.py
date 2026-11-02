"""Replay the original ordered-map split representations at their marked boundaries."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import json
from pathlib import Path
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check import complete_frames, owner_histories, static_refusals
import custody
from marks import capture, digest
from products import ACTORS, KINDS, ROOT, SDK, SOURCE, issue, source_tree

PANELS = {'midpoint':'28647','phases':'28800','packed':'28828','directory':'29058'}


def original(panel):
    with gzip.open(HERE / 'history.json.gz', 'rt') as f:
        rows = [r for r in json.load(f) if r['panel'] == PANELS[panel]]
    isolated = {(r['role'],r['kind'],tuple(r['frame'])):r['ir'] for r in rows if r['scope']=='outlined-split'}
    for r in rows:
        n,q,_,reverse = r['frame']
        if r['digest'] != digest(r['kind'],n,q,reverse) or r['ir'] <= 0:
            raise ValueError((r['record'],'original complete outcome'))
        if r['scope'] == 'outlined-whole' and isolated[r['role'],r['kind'],tuple(r['frame'])] != r['edge']:
            raise ValueError((r['record'],'direct and same-run split counts'))
        if r['scope'] == 'phases' and (sum(r['phases']) != r['ir'] or r['phases'][1] != r['edge']):
            raise ValueError((r['record'],'construction + split + drain'))
    return rows


def select(panel, rows, full):
    if full:
        return rows
    if panel == 'midpoint':
        return [r for r in rows if r['kind']=='map-word' and r['frame']==[4096,4096,0,0]
                and r['scope']=='outlined-split']
    if panel == 'phases':
        return [r for r in rows if r['kind']=='map-owner' and r['frame']==[4096,4096,2,1]
                and r['role'] in ('paged','packed64','rust')]
    return [r for r in rows if r['kind']=='map-word' and r['frame']==[64,64,2,0] and
            (panel=='directory' or r['role'] in ('exterior','packed32','rust'))]


def program_jobs(rows, stages, control):
    jobs = [dict(r,stage='historical') for r in rows if 'historical' in stages]
    for stage in ('before','after'):
        if stage in stages:
            jobs += [dict(r,stage=stage) for r in rows if r['role']!='rust']
    shapes = {(r['kind'],tuple(r['frame']),r['scope']):r for r in rows}
    for stage,role in [('before','released'),('after','released'),('control','rust'),('control','cpp')]:
        if (role=='released' and stage not in stages) or (stage=='control' and not control):
            continue
        old_rust = {(r['kind'],tuple(r['frame']),r['scope']) for r in rows if r['role']=='rust'}
        for shape,r in shapes.items():
            if role=='rust' and 'historical' in stages and shape in old_rust:
                continue
            jobs.append(dict(r,stage=stage,role=role,pid=None,edge=None))
    return jobs


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('panel',choices=PANELS)
    p.add_argument('--repo',type=Path,default=ROOT)
    p.add_argument('--cache',type=Path,default=Path('.cache/vive-bench/btree-split-representations'))
    p.add_argument('--products',type=Path,help='prepared historical/before/after actor directories')
    for sdk in SDK:
        p.add_argument('--'+sdk+'-core',type=Path)
    p.add_argument('--cc',default='clang-18')
    p.add_argument('--cxx',default='clang++-18')
    p.add_argument('--rustc',default='rustc')
    p.add_argument('--lean',default='lean')
    p.add_argument('--lake',default='lake')
    p.add_argument('--stages',nargs='+',choices=('historical','before','after'),default=['historical','before','after'])
    p.add_argument('--no-controls',action='store_true',help='omit the additional Clang++ and Rust comparison programs')
    p.add_argument('--jobs',type=int,default=4)
    p.add_argument('--full',action='store_true',help='all original rows and both complete ordered results')
    p.add_argument('--prepare',action='store_true')
    p.add_argument('--check',action='store_true',help='complete ordered outputs and allocation refusals, without Callgrind')
    p.add_argument('--custody',action='store_true',help='also exercise the original page/owner movement and allocation-refusal observer')
    p.add_argument('--sanitizer-cc',help='Clang with a matching ASan/UBSan runtime for the original custody product')
    p.add_argument('--static',action='store_true',help='run the four original packed-map checker refusals')
    p.add_argument('--regrade',action='store_true',help='regrade the recorded outputs, direct edges and phase sums')
    p.add_argument('--work',type=Path,help='keep all fresh Callgrind files')
    p.add_argument('--out',type=Path)
    args = p.parse_args()
    args.cache = args.cache.resolve()
    if args.static and args.panel not in ('phases','packed'):
        p.error('--static runs the original packed-map admission forms under phases or packed')
    if args.custody and 'historical' not in args.stages:
        p.error('--custody uses the original historical source and page hooks')
    history = original(args.panel)
    rows = select(args.panel,history,args.full)
    result = dict(panel=args.panel,original_processes=len(history),
                  original_parts=sum(3 if r['scope']=='phases' else 1 for r in history),
                  selected_original_processes=len(rows))
    if not args.regrade:
        jobs = program_jobs(rows,args.stages,not args.no_controls)
        keys = sorted({('historical' if j['stage']=='control' else j['stage'],j['role'],j['kind']) for j in jobs})
        if not args.products:
            for _,role,_ in keys:
                if role in ACTORS:
                    source_tree(args,role)
        def prepare(key):
            stage,role,kind = key
            if args.products:
                return args.products.resolve() / stage / role / kind
            return issue(args,stage,role,kind)
        started = time.monotonic()
        # A cold issuer build is shared by many actors. Materialize it once before parallel marks.
        with ThreadPoolExecutor(max_workers=1 if not args.products else args.jobs) as pool:
            programs = dict(zip(keys,pool.map(prepare,keys),strict=True))
        result['prepare_seconds'] = time.monotonic()-started
        if not args.prepare:
            all_frames = [list(map(int,line.split())) for line in (SOURCE/'cases.tsv').read_text().splitlines()]
            selected = [list(k) for k in dict.fromkeys(tuple(r['frame']) for r in rows)]
            frames = all_frames if args.full else [[0,0,0,0],[1,1,0,1],*selected]
            def check(key):
                stage,role,kind = key
                folder=programs[key]
                record = complete_frames(folder,kind,frames)
                if kind=='map-owner' and role not in ('cpp','rust'):
                    guards = [[1,1,0,1],[9,9,2,1]] if args.full else [[1,1,0,1]]
                    record['owners'] = owner_histories(folder/'owner-check',guards)
                return dict(stage=stage,role=role,kind=kind,**record)
            with ThreadPoolExecutor(max_workers=args.jobs) as pool:
                result['checked'] = list(pool.map(check,keys))
            if args.static:
                result['static_refusals'] = {}
                for stage in args.stages:
                    key = stage, 'packed64', 'map-owner'
                    with tempfile.TemporaryDirectory(prefix='split-off-refusal-') as tmp:
                        folder = programs[key] if key in programs else prepare(key)
                        result['static_refusals'][stage] = static_refusals(folder,SOURCE/'refusals',Path(tmp))
            if args.custody:
                traces = custody.history()
                result['page_custody'] = [custody.run(args,r,traces[r]) for r in custody.PANEL_ROLES[args.panel]]
            if not args.check:
                with tempfile.TemporaryDirectory(prefix='split-off-marks-') as tmp:
                    work = args.work or Path(tmp)
                    work.mkdir(parents=True,exist_ok=True)
                    def measure(job):
                        ordinal,row = job
                        stage = 'historical' if row['stage']=='control' else row['stage']
                        exe = programs[stage,row['role'],row['kind']] / (
                            'clang-pristine' if row['scope']=='pristine-whole' else 'clang-outlined')
                        measured = capture(exe,row,work,ordinal)
                        if row['stage']=='historical':
                            measured['original_ir']=row['ir']
                            measured['matches_original']=all(measured.get(k)==row.get(k) for k in ('ir','edge','phases'))
                        return measured
                    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
                        result['profiles'] = list(pool.map(measure,enumerate(jobs)))
    if args.out:
        args.out.parent.mkdir(parents=True,exist_ok=True)
        with (gzip.open if args.out.suffix=='.gz' else open)(args.out,'wt') as stream:
            json.dump(result,stream,separators=(',',':'))
            stream.write('\n')
    print(json.dumps(dict(original_processes=len(history),original_parts=result['original_parts'],
                          fresh_processes=len(result.get('profiles',[])),programs=len(result.get('checked',[])))))


if __name__ == '__main__':
    main()
