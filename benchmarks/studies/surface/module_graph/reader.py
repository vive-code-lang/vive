"""Check saved compiler outputs and summarize measured per-process resource use."""
import base64
import json
from pathlib import Path
from statistics import median
from tempfile import TemporaryDirectory
import sys

ROOTS = ('entry', 'left', 'right', 'units', 'other')
SHARED = {'entry', 'left', 'right', 'units'}
CHANGED = {'original': set(), 'private-units': SHARED, 'public-units': SHARED,
           'other-private': {'entry', 'other'}, 'broken-provider': SHARED, 'restored': set()}
CLOSURE = {'entry': set(ROOTS), 'units': {'units'}, 'left': {'left', 'units'},
           'right': {'right', 'units'}, 'other': {'other'}}
REJECTED = {'entry', 'left', 'right'}


def read(path):
    return json.loads(path.read_text())


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def clock_summary(samples):
    fields = ('wall_ns','user_ns','system_ns','peak_rss_bytes')
    summary = {key:median(row[key] for row in samples) for key in fields if key in samples[0]}
    if 'user_ns' in summary:
        summary['process_cpu_ns'] = median(row['user_ns'] + row['system_ns'] for row in samples)
    return summary


def semantic_stream(path, extension):
    data = path.with_suffix(extension).read_bytes()
    return json.loads(data) if data else None


def inspect(directory):
    meta = read(directory/'meta.json')
    require(set(meta['cases']) == set(CHANGED) and set(meta['roots']) == set(ROOTS), 'case population')
    original = {}
    standalone_peaks = []
    all_accepted = {name: [] for name in ('cold', 'warm', 'load', 'freshness')}
    by_case = {}
    totals = {'accepted': 0, 'rejected': 0, 'stale': 0, 'unavailable_revision': 0, 'worker_commands': 0}
    for case, changed in CHANGED.items():
        arms = {arm: [] for arm in ['cold-a', 'warm', 'cold-b']}
        load, freshness = [], []
        for root in ROOTS:
            dest = directory/case/root
            graph = read(dest/'graph.json')
            reason = f'{case}/{root}'
            fails = case == 'broken-provider' and root in REJECTED
            stale = root in changed
            require(graph['retained_graph_fresh'] == (not stale), reason + ' retained freshness')
            if fails:
                require(graph['revision'] is None and graph['source_files'] is None, reason + ' absent revision')
            else:
                require(graph['revision'] is not None and (graph['revision'] != graph['previous_revision']) == stale,
                        reason + ' source revision')
                require(graph['source_files'] == sorted(name+'.vive' for name in CLOSURE[root]), reason + ' closure')
            totals['stale'] += stale
            totals['unavailable_revision'] += fails
            totals['rejected' if fails else 'accepted'] += 1
            load.append(graph['load'])
            freshness.append(graph['freshness'])
            if not fails:
                for kind in ('load', 'freshness'):
                    all_accepted[kind].append(graph[kind])
            outputs = []
            for sample in range(meta['rounds']):
                for arm in arms:
                    prefix = dest/f'{arm}-{sample}'
                    row = read(prefix.with_suffix('.json'))
                    require(row['status'] == (2 if fails else 0), reason + ' process status')
                    require(row['wall_ns'] > 0, reason + ' absent elapsed time')
                    if arm != 'warm':
                        require(row['peak_rss_bytes'] > 0, reason + ' absent child peak RSS')
                    arms[arm].append(row)
                    if not fails:
                        all_accepted['warm' if arm == 'warm' else 'cold'].append(row)
                    outputs.append(tuple(semantic_stream(prefix, ext) for ext in ['.stdout', '.stderr']))
                    totals['worker_commands'] += 1
                rss = dest/f'rss-{sample}'
                if 'empty_command_peak_rss_bytes' in meta:
                    native = read(rss.with_suffix('.json'))
                    require(native['status'] == (2 if fails else 0), reason + ' native-launched status')
                    outputs.append(tuple(semantic_stream(rss, ext) for ext in ['.stdout', '.stderr']))
                    if not fails:
                        standalone_peaks.append(native['peak_rss_bytes'])
                    totals['worker_commands'] += 1
            require(all(output == outputs[0] for output in outputs), reason + ' complete worker records disagree')
            stdout, stderr = outputs[0]
            if fails:
                require(stdout is None, reason + ' invalid provider emitted an interface')
                diag = stderr['diagnostic']
                require(graph['checked_diagnostic'] == diag and diag['code'] == 'S_IMPORT'
                        and diag['source'] == root+'.vive' and (diag['line'], diag['column']) == (2, 8),
                        reason + ' source diagnostic')
                continue
            require(stderr is None and graph['checked_diagnostic'] is None, reason + ' unexpected diagnostic')
            api = stdout
            if case == 'original':
                original[root] = api
            api_changes = (case == 'public-units' and root in SHARED) or (case == 'broken-provider' and root == 'units')
            require((api != original[root]) == api_changes, reason + ' complete API')
            require((api['fingerprint'] != original[root]['fingerprint']) == api_changes, reason + ' fingerprint')
            if case == 'public-units':
                if root in SHARED:
                    domains = api['domains']
                    name = 'units.N' if 'units.N' in domains else 'N'
                    require(domains[name] == [0, 8], reason + ' public units domain')
                if root in ('entry', 'other'):
                    domains = api['domains']
                    name = 'other.N' if root == 'entry' else ('other.N' if 'other.N' in domains else 'N')
                    require(domains[name] == [0, 7], reason + ' independent domain')
            if case == 'broken-provider' and root == 'units':
                require(api['module'] == 'typo', reason + ' standalone module identity')
        by_case[case] = {arm: clock_summary(rows) for arm, rows in arms.items()}
        by_case[case].update(freshness=clock_summary(freshness), load=clock_summary(load))
    result = dict(meta=meta, counts=totals, median_per_root=by_case,
                  accepted_medians={key: clock_summary(rows) for key, rows in all_accepted.items()})
    if standalone_peaks:
        result['admitted_cold_peak_rss_bytes'] = dict(minimum=min(standalone_peaks), median=median(standalone_peaks),
                                                       maximum=max(standalone_peaks))
    return result


def inspect_path(path):
    if path.is_dir():
        return inspect(path)
    with TemporaryDirectory(prefix='vive-module-receipts-') as scratch:
        root = Path(scratch)
        with path.open() as lines:
            for line in lines:
                name, encoded = json.loads(line)
                target = root/name
                if Path(name).is_absolute() or '..' in Path(name).parts:
                    raise ValueError('invalid receipt path')
                target.parent.mkdir(parents=True, exist_ok=True)
                with target.open('xb') as raw:
                    raw.write(base64.b64decode(encoded, validate=True))
        return inspect(root)


if __name__ == '__main__':
    print(json.dumps(inspect_path(Path(sys.argv[1])), indent=2))
