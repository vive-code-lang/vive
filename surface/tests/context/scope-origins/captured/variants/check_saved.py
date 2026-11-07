# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Saved12-worker consistency; one exact frozen pure receiver, no target code."""
import argparse
import os
from pathlib import Path
import stat
import sys

sys.dont_write_bytecode = True
HERE = 'surface/tests/context/scope-origins/captured/variants/'
PRODUCER = 'be7b5b589a9d8c37a4603073ad5f53ac1f29bdf0'
REPORT = '4b5ae9e4ac4a559806f7e7c6319676994f92912e'
RECEIVER = 'ea42f7d4ad48ea037c0d6df8c837d7dbd7fecfe7'
SELECTION = '711c5f65b89abef868565d486dee4ff3cec5cc68'

def need(value, reason):
    if not value:
        raise ValueError(reason)

def read(path):
    need(path.is_absolute() and path.resolve(strict=True) == path, 'canonical regular selected path')
    with os.fdopen(os.open(path, os.O_RDONLY | os.O_NONBLOCK | os.O_CLOEXEC | os.O_NOFOLLOW), 'rb') as f:
        before = os.fstat(f.fileno()); need(stat.S_ISREG(before.st_mode), 'regular selected file')
        raw = f.read(); after = os.fstat(f.fileno())
    stamp = lambda s: (s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns, s.st_mode)
    need(stamp(before) == stamp(after) == stamp(path.lstat()) and len(raw) == before.st_size, 'file changed while read')
    return raw, before

def inspect(artifacts, origin, cases, origin_cases, frozen, origin_root):
    for p in (artifacts, cases, frozen):
        need(p.is_absolute() and p.resolve(strict=True) == p and p.is_dir(), 'canonical explicit selected roots')
    import hashlib
    blob = lambda b: hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()
    rp = frozen / HERE / 'receiver.py'; code, _ = read(rp)
    need(len(code) == 9096 and blob(code) == RECEIVER, 'exact3a838 pure receiver source')
    m = dict(__file__=str(rp), __name__='saved_variant_receiver')
    exec(compile(code, str(rp), 'exec', dont_inherit=True), m)
    same, decode = m['same'], m['strict_json']
    for name, digest in dict(m['OBJECTS'], **{'identities.json': m['IDENTITIES_BLOB']}).items():
        same(blob(read(frozen / HERE / name)[0]), digest, 'canonical frozen manual object')
    receiver = m['Receiver'](frozen)
    raw, _ = read(artifacts / 'report.json'); d = decode(raw)
    need(len(raw) == 43321 and blob(raw) == REPORT, 'Root-selected completed report')
    same([d['schema'], d['source_revision'], d['status'], d['first_failure'], d['failures']],
         ['trusted-origin-variant-controller/1', PRODUCER, 'passed-twelve-trusted-origin-workers', None, []], 'complete producer envelope')
    same([d[k] for k in ('workers_completed', 'workers_validated', 'healthy', 'fault', 'reported_checked_queries', 'predicted_snapshot_invocations', 'predicted_child_attempts', 'observed_inner_query_count')],
         [12, 12, 6, 6, 12, 20, 18, None], 'actual counts versus source predictions')
    same(d['source_predictions'], dict(snapshot_invocations=20, child_attempts=18, healthy_reported_queries=12), 'source predictions')
    same(d['modes'], {str(n):dict(completed=6, validated=6, healthy=3, fault=3, reported_queries=6) for n in (0, 1)}, 'two complete modes')
    same(d['profile_selection_blob'], m['IDENTITIES_BLOB'], 'Root f35 identities')
    selection_raw, _ = read(frozen / HERE / 'execution-selection.json')
    same(blob(selection_raw), SELECTION, 'Root external execution selection7a005')
    selection = decode(selection_raw)
    same([selection['artifacts'], selection['case_root']], [str(origin), str(origin_cases)], 'explicit recorded roots')
    packet = decode(read(frozen / HERE / 'CASES.json')[0]); positives = decode(read(frozen / HERE / 'POSITIVES.json')[0])
    env = dict(PATH='/usr/sbin:/usr/bin:/bin', LC_ALL='C.UTF-8', TZ='UTC')
    planned = []; reported_queries = 0
    for index, slot in enumerate(packet['actor_order']):
        variant, mode, kind = slot['pair'], slot['mode'], slot['kind']
        installed = selection['installations']['healthy' if kind == 'healthy' else variant]['directory']
        argv = [selection['interpreter']['invocation'], '-I', '-S', '-B'] + (['-O'] if mode == 1 else [])
        argv += [str(Path(installed) / s) for s in ('captured_loader.py', 'profile.json', 'bundle.json')]
        argv += [str(origin / 'workers' / str(index).zfill(2) / 'request.json')]
        planned.append(dict(index=index, mode=mode, variant=variant, anchor=slot['anchor'], kind=kind,
                            argv=argv, cwd=str(origin_root), environment=env, timeout=600))
    same(len(planned), 12, 'manual12 actor bound'); same(d['planned'], planned, 'independent frozen order/argv/settings')
    same(len(d['actors']), 12, 'complete actor rows')
    same(d['controller_python']['logical'], selection['interpreter']['invocation'], 'recorded controller logical image')
    same(d['controller_python']['canonical'], selection['interpreter']['canonical'], 'recorded canonical image')
    same(d['controller_python']['logical_identity'], selection['interpreter']['logical_identity'], 'recorded link identity')
    def mapped(path):
        p = Path(path); need(p.is_absolute() and str(p) == path, 'recorded file path shape')
        if p.is_relative_to(origin): return artifacts / p.relative_to(origin)
        need(p.is_relative_to(origin_cases), 'unselected reported file root'); return cases / p.relative_to(origin_cases)
    files = {}; same(len(d['files']), 39, 'three inputs plus36 worker files')
    for row in d['files']:
        need(row['path'] not in files, 'duplicate reported file'); files[row['path']] = row
        raw, physical = read(mapped(row['path']))
        need(len(row['identity']) == 6 and all(type(v) is int for v in row['identity']), 'identity6 types')
        same([len(raw), blob(raw), stat.S_IMODE(physical.st_mode)], [row['bytes'], row['blob'], stat.S_IMODE(row['identity'][5])], 'reported bytes/blob/mode')
        same(row['identity'][2], row['bytes'], 'recorded stat size')
    source_rows = [r['original_full_record']['source'] for r in positives['records']] + [positives['provider_full_literal']['source']]
    case_paths = ('pair/source.vive', 'shadow.vive', 'providers/reader.vive')
    for relative, source in zip(case_paths, source_rows):
        same(source['requested'], '$CASE_ROOT/' + relative, 'manual source association')
        record = files[str(origin_cases / relative)]
        same([record['bytes'], record['blob']], [source['bytes'], source['blob']], 'frozen complete source/provider inputs')
    largest_wire = 0
    for actor, expected in zip(d['actors'], planned):
        same(actor, dict(expected, outcome='completed', validated=True, returncode=0), 'actual complete actor record')
        base = origin / 'workers' / str(actor['index']).zfill(2)
        paths = [str(base / name) for name in ('request.json', 'stdout.bin', 'stderr.bin')]
        need(all(p in files for p in paths), 'all request/W/stderr inventory associations')
        request_raw, wire, err = [read(mapped(p))[0] for p in paths]
        request = decode(request_raw); expected_request = receiver.expected_request(actor['variant'])
        import json
        same(request_raw.decode('utf-8'), json.dumps(expected_request, sort_keys=True, separators=(',', ':'), ensure_ascii=False, allow_nan=False) + '\n', 'exact original request wire')
        value = receiver.receive(actor['variant'], actor['mode'], actor['kind'], sent_request=request,
                                 returncode=actor['returncode'], stdout=wire, stderr=err)
        same(value, receiver.expected_reply(actor['variant'], actor['mode'], actor['kind']), 'entire typed W including boundary/authority')
        largest_wire = max(largest_wire, len(wire))
        if actor['kind'] == 'healthy':
            count = value['result']['dependencies']['query']['checked_queries']
            same(count, 2, 'healthy worker-reported checked queries'); reported_queries += count
    same(reported_queries, 12, 'sum worker-reported queries')
    expected_files = {str(origin_cases / p) for p in case_paths} | {str(origin / 'workers' / str(n).zfill(2) / name) for n in range(12) for name in ('request.json', 'stdout.bin', 'stderr.bin')}
    same(sorted(files), sorted(expected_files), 'exact reported39 namespace')
    physical = set()
    for p in artifacts.rglob('*'):
        need(not p.is_symlink(), 'selected run symlink')
        if p.is_file(): physical.add(str(origin / p.relative_to(artifacts)))
        else: need(p.is_dir(), 'selected run special file')
    same(sorted(physical), sorted({p for p in expected_files if Path(p).is_relative_to(origin)} | {str(origin / 'report.json')}), 'complete37 run files')
    return dict(status='passed-saved-twelve-variant-consistency', producer=PRODUCER, report_blob=REPORT,
                receiver_git='3a8386c176ca3f2175848edc32a115514e90bf8b', receiver_blob=RECEIVER,
                reported_files=39, workers=12, healthy=6, fault=6, worker_reported_queries=12,
                source_predicted_snapshots=20, source_predicted_child_attempts=18, observed_inner_query_count=None,
                largest_W_bytes=largest_wire, limits='Saved byte/mode/typed-envelope consistency; no execution authentication, independent child-count observation, public facts/edit authority or new target execution.')

def main():
    p = argparse.ArgumentParser()
    for name in ('artifacts', 'origin-run', 'cases', 'origin-cases', 'frozen-root', 'origin-root', 'output'): p.add_argument('--' + name, type=Path, required=True)
    a = p.parse_args(); need(not a.output.exists(), 'fresh output required')
    def audit(event, args):
        if event in ('subprocess.Popen', 'os.system', 'os.fork', 'os.posix_spawn', 'os.kill', 'os.killpg', 'socket.connect') or event.startswith(('os.exec', 'ctypes.')):
            raise RuntimeError('saved inspector forbids process/signal/network/foreign calls')
        if event == 'import' and args[0].split('.')[0] in ('surface', 'compiler', 'threading', 'subprocess'):
            raise RuntimeError('saved inspector forbids target/thread imports')
    sys.addaudithook(audit)
    import json
    try:
        result = inspect(a.artifacts, a.origin_run, a.cases, a.origin_cases, a.frozen_root, a.origin_root); code = 0
    except Exception as e: result = dict(status='refused-saved-variants', error=type(e).__name__, reason=str(e)); code = 1
    raw = json.dumps(result, sort_keys=True, indent=2) + '\n'
    with a.output.open('x') as f: f.write(raw)
    print(raw, end=''); return code

if __name__ == '__main__':
    raise SystemExit(main())
