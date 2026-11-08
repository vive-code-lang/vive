# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Inspect the known owned-join gate using saved regular bytes and stdlib only."""
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import sys

REVISION = '9b3d24229e0d39a2ba6425022acca397ff1d819a'
ROOT = '/home/shahzad/~~/vive'
RUN = Path('/tmp/vive-custody-owned-join-gate-20261108-01')
CASE = Path('/tmp/vive-custody-owned-join-20261108-01')
IDS = ('J01-healthy', 'J02-unused', 'J03-provider-drift', 'J04-source-drift')
ENV = dict(PATH='/usr/sbin:/usr/bin:/bin', LC_ALL='C.UTF-8', TZ='UTC')
MANUAL = (
    ('DATA.json', 42155, '2b56f4ff1077376f071a497ec2465202eb522827'),
    ('PLAN.md', 9216, 'a3c6be8611b23082e2ed883c4447f50004744e1e'),
    ('SOURCE-PINS.json', 4432, 'f723d0cc6756c7182e2c99415538d97f1b361e72'),
    ('ROOT-CONTROLS.json', 3885, 'a23983dd3110798a82f869c54b64e3baba237b6f'),
    ('MANUAL-MANIFEST.json', 950, 'd602581b34e22a80f21a6c93ba4b38edba766dee'),
    ('SOURCE-ADDENDUM.md', 1244, '9ed8c68f4d49b701441ecbcb32cda0a65df5fb43'),
    ('execution-selection.json', 924, '61d0cb19bf58ee187c9698858aeee60d33b825bb'))
IMAGES = dict(bootstrap_b64=(9766, 'ba1ca5fe1d561ee85f720184e3cc8fb20169b805'),
    profile_b64=(8520, 'ea8967282c7550c9d400e1fa45568f83eb5c71a5'),
    bundle_b64=(662030, 'bb2a74514c0b8589287c3e671d4d4ad08ca659c5'))


class SavedError(ValueError):
    pass


def need(value, reason):
    if not value:raise SavedError(reason)


def blob(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=False, allow_nan=False).encode('utf-8')


def same(actual, expected, reason):
    need(canonical(actual) == canonical(expected), reason)


def strict(raw):
    def pairs(rows):
        result = {}
        for key, value in rows:need(key not in result, 'duplicate JSON key'); result[key] = value
        return result
    def number(_):raise SavedError('integer JSON required')
    value = json.loads(raw.decode('utf-8'), object_pairs_hook=pairs, parse_float=number, parse_constant=number)
    canonical(value)  # Also reject unpaired Unicode surrogates.
    return value


def keys(value, expected, reason):
    need(type(value) is dict and set(value) == set(expected), reason)


def identity(info):
    return [info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns, info.st_ctime_ns, info.st_mode]


def read(path, ceiling, known=None):
    need(path == path.resolve(strict=True), 'noncanonical saved file')
    with os.fdopen(os.open(path, os.O_RDONLY | os.O_NONBLOCK | os.O_CLOEXEC | os.O_NOFOLLOW), 'rb') as stream:
        before = os.fstat(stream.fileno()); need(stat.S_ISREG(before.st_mode) and before.st_size <= ceiling, 'saved file kind/budget')
        raw = stream.read(ceiling+1)
        need(len(raw) <= ceiling and len(raw) == before.st_size and
             identity(before) == identity(os.fstat(stream.fileno())) == identity(path.lstat()), 'saved file changed/budget')
    if known is not None:need((len(raw), blob(raw)) == tuple(known), 'saved byte object differs: '+path.name)
    return raw


def regular_tree(path):
    files = []; nodes = []
    for node in [path, *path.rglob('*')]:
        info = node.lstat(); need(not node.is_symlink() and (stat.S_ISREG(info.st_mode) or stat.S_ISDIR(info.st_mode)), 'saved tree alias/special node')
        relative = str(node.relative_to(path)); nodes.append(relative)
        if stat.S_ISREG(info.st_mode):files.append(relative)
    return sorted(files), sorted(nodes)


def historical(fact, size=None, owned=False):
    keys(fact, ('bytes', 'blob', 'identity'), 'historical file fields')
    ident = fact['identity']
    need(type(fact['bytes']) is int and fact['bytes'] >= 0 and type(fact['blob']) is str
         and re.fullmatch('[0-9a-f]{40}', fact['blob']) is not None and type(ident) is list and len(ident) == 6
         and all(type(n) is int for n in ident) and ident[2] == fact['bytes'] and stat.S_ISREG(ident[5]), 'historical file identity')
    if size is not None:need(fact['bytes'] == size, 'historical file size')
    if owned:need(stat.S_IMODE(ident[5]) == 0o600, 'historical owned mode')


def frame(data, case):
    deps = dict(data['worker_dependency_base']); deps.update(case['worker_dependency_values'])
    result = dict(data['worker_result_base']); result.update(facts=data['exact_facts'], dependencies=deps)
    raw = canonical({**data['worker_header'], 'result':result})+b'\n'
    same(dict(bytes=len(raw), blob=blob(raw), sha256=hashlib.sha256(raw).hexdigest()), case['worker_stdout_framing'], 'independent complete W framing')
    need(len(raw) <= 16384 and raw.count(b'\n') == 1, 'complete worker frame cap')
    return raw


def stdin_images(raw, request, data):
    need(len(raw) <= 2*1024*1024 and raw.endswith(b'\n') and raw.count(b'\n') == 1, 'stdin budget/framing')
    value = strict(raw); keys(value, (*IMAGES, 'request'), 'complete stdin envelope')
    same(value['request'], request, 'stdin request association')
    need(raw == canonical(value)+b'\n', 'canonical stdin envelope')
    decoded = {}
    for name, known in IMAGES.items():
        encoded = value[name]; need(type(encoded) is str and len(encoded) <= 4*((known[0]+2)//3), 'encoded image budget')
        image = base64.b64decode(encoded, validate=True)
        need((len(image), blob(image)) == known, 'known admitted image differs')
        decoded[name] = image
    profile = strict(decoded['profile_b64']); keys(profile, ('schema', 'namespaces', 'members', 'entrypoint'), 'profile keys')
    same([profile['schema'], profile['namespaces'], profile['entrypoint']],
         ['vive-captured-profile/1', ['surface', 'surface.tools'], 'surface.tools.worker'], 'complete selected profile')
    capture = data['worker_dependency_base']['capture']; objects = capture['objects']
    need(len(objects) == 43 and len(profile['members']) == 43, 'full43 profile')
    pairs = []
    for row in profile['members']:
        keys(row, ('module', 'path', 'package', 'blob'), 'profile row')
        name = row['module']; package = name == 'surface.compiler'
        need(type(name) is str and type(row['package']) is bool and row['package'] is package
             and row['path'] == name.replace('.', '/')+('/__init__.py' if package else '.py'), 'logical profile row')
        pairs.append([name, row['blob']])
    same(pairs, objects, 'complete selected43 objects/order')
    need(blob(canonical(profile)) == capture['installation'] == data['worker_header']['installation'] == '865b5e815c8650e2206e69eae7a3e871f8c7dc37', 'known profile identity')
    bundle = strict(decoded['bundle_b64']); keys(bundle, ('schema', 'members'), 'bundle keys')
    need(bundle['schema'] == 'vive-captured-bundle/1' and type(bundle['members']) is list and len(bundle['members']) == 43, 'full43 bundle')
    expected = dict(objects); seen = set(); total = 0
    for row in bundle['members']:
        keys(row, ('module', 'source_b64'), 'bundle row'); name = row['module']
        need(type(name) is str and name in expected and name not in seen and type(row['source_b64']) is str, 'bundle membership')
        source = base64.b64decode(row['source_b64'], validate=True)
        need(len(source) <= 256*1024 and blob(source) == expected[name], 'bundle source object')
        source.decode('utf-8'); total += len(source); seen.add(name)
    need(total == capture['source_bytes'] == 493674 and len(seen) == 43, 'complete source bytes')


def inspect(evidence):
    root = evidence.resolve(strict=True); manual = root/'manual'; run = root/'run'
    manual_bytes = {name:read(manual/name, size, (size, digest)) for name,size,digest in MANUAL}
    same(regular_tree(manual)[1], sorted(['.', *manual_bytes]), 'closed manual7 subtree')
    data = strict(manual_bytes['DATA.json']); live = strict(manual_bytes['execution-selection.json'])
    report = strict(read(run/'report.json', 65940, (65940, '169b5e1d72bc20254b779363ec0e574f69f68bff')))
    selected = strict(read(root/'root-selection.json', 1954, (1954, '1466e32fedc0806d49978a0c143eeebb4f181bc2')))
    review = strict(read(root/'root-review.json', 2331, (2331, 'bb2d2cbdbf4d3776dec9b5acdc99be80903575a6')))
    for channel in ('stdout', 'stderr'):need(read(root/('parent.'+channel), 0) == b'', 'parent stream differs')
    guards = [part+':'+case for case in IDS for part in ('before', 'after')]+['final', 'finally']
    totals = dict(join_calls=4, host_snapshots=8, workers_completed=3, complete_worker_frames_admitted=3,
        planned_writes=2, returned_join_successes=1, returned_source_failures=1, expected_drift_exceptions=2,
        worker_reported_observations=6, independent_worker_inner_count=None, query_children_predicted=14)
    same({k:report[k] for k in totals}, totals, 'complete counts')
    same([report['schema'], report['status'], report['source_revision'], report['guards'], report['failures'], report['first_failure']],
         ['owned-join-four-call-gate/1', 'passed-owned-join-gate', REVISION, guards, [], None], 'report status/causes/order')
    same([r['id'] for r in data['records']], list(IDS), 'manual case order')
    same([r['id'] for r in report['cases']], list(IDS), 'reported case order')
    same(report['parent_runtime'], live['parent_runtime'], 'selected parent runtime')
    controller = ROOT+'/surface/tests/context/custody-owned-join/check_live.py'
    expected_argv = [ROOT+'/.venv/bin/python', '-I', '-S', '-B', '-X', 'pycache_prefix='+str(RUN/'pycache'), controller, '--source-revision', REVISION]
    same([selected['producing_revision'], selected['argv'], selected['environment'], selected['cwd']],
         [REVISION, expected_argv, ENV, ROOT], 'Root selected invocation')
    same(report['argv'], [controller, '--source-revision', REVISION], 'reported argv')
    need(report['cwd'] == ROOT and len(report['inputs']) == 78, 'historical input/cwd association')
    for fact in report['inputs'].values():historical(fact)
    installed = '/tmp/vive-parser95df-encoding-20261108-01/installation/'
    known_inputs = {installed+'captured_loader.py':IMAGES['bootstrap_b64'], installed+'profile.json':IMAGES['profile_b64'],
        installed+'bundle.json':IMAGES['bundle_b64'], installed+'approval.json':(15882, 'b986224d996956bfdb54d78f4b0e4f695f54675c'),
        installed+'manifest.json':(14826, 'cfcb75876d0026b5a587f295f8b86e7cc2dae528'),
        ROOT+'/docs/research/results/surface-custody-context/sealed-query/normal/inputs/declarations.elf':(37839408, '720751b17e2af30bb204c480952f007eec9962aa'),
        ROOT+'/docs/research/results/surface-custody-context/integration/core-integration-private-groups/query-build-record.json':(106884, '94f750fb6cdd88930206e962e282fb6b2fd83474'),
        ROOT+'/surface/tests/context/custody-owned-join/check_live.py':(28553, '4cd28141345f63f4ecb2f8c7cffd482697b866dc')}
    for path, known in known_inputs.items():
        fact = report['inputs'][path]; same([fact['bytes'], fact['blob']], list(known), 'selected historical tool/image object')
    same([review['source_revision'], review['actual_normal_calls'], review['actual_host_snapshot_returns'],
          review['actual_workers_completed_and_admitted'], review['worker_reported_observations'], review['independent_worker_inner_count'], review['guards'], review['first_failure']],
         [REVISION, 4, 8, 3, 6, None, 10, None], 'Root post-run review facts')
    expected_names = {'report.json'}; final_bytes = {}; initial = {}; final = {}; expected_dirs = {str(CASE)}
    worker_bytes = stdin_bytes = request_bytes = host_bytes = 0

    def artifact(fact, name, ceiling):
        keys(fact, ('path', 'bytes', 'blob', 'identity'), 'artifact fields')
        need(fact['path'] == str(RUN/name), 'historical artifact path association')
        historical({k:v for k,v in fact.items() if k != 'path'}, owned=True)
        expected_names.add(name)
        return read(run/name, ceiling, (fact['bytes'], fact['blob']))

    for case, record in zip(data['records'], report['cases']):
        identifier = case['id']; worker = identifier != 'J02-unused'; drift = case['intervention'] is not None
        fields = {'id', 'host', 'objects', 'origins', 'prepares', 'workers', 'admitted', 'write_complete'}
        if worker:fields.update(('argv', 'cwd', 'environment', 'request', 'stdin', 'returncode', 'actual_argv', 'stdout', 'stderr'))
        if drift:fields.update(('post_input', 'post_identity', 'expected_exception'))
        elif worker:fields.update(('legacyreply', 'facts'))
        else:fields.add('legacyreply')
        keys(record, fields, 'closed case fields/no partial facts')
        same([record[k] for k in ('objects', 'origins', 'prepares', 'workers', 'admitted', 'write_complete')],
             [int(worker), 0, int(worker), int(worker), int(worker), drift], 'case work suppression/counts')
        need(type(record['host']) is list and len(record['host']) == 2, 'two complete host observations')
        for index, host in enumerate(record['host']):
            keys(host, ('returncode', 'stdout', 'stderr'), 'host result fields'); same(host['returncode'], 0, 'host returncode')
            raw = artifact(host['stdout'], identifier+f'-host{index}-stdout.bin', 32*1024*1024)
            need(artifact(host['stderr'], identifier+f'-host{index}-stderr.bin', 65536) == b'', 'host stderr')
            text = data['inputs'][case['query_calls'][index]['provider_text']]['utf8']
            same(strict(raw), dict(version=1, entry=case['provider'], sources=[[case['provider'], text]],
                 interface=data['host_expected_interface']), 'complete typed host snapshot')
            host_bytes += len(raw)
        if worker:
            expected = frame(data, case)
            raw = artifact(record['stdout'], identifier+'-worker-stdout.bin', 16384)
            need(raw == expected, 'complete canonical worker W differs')
            need(artifact(record['stderr'], identifier+'-worker-stderr.bin', 65536) == b'', 'worker stderr')
            same(record['returncode'], 0, 'worker returncode'); worker_bytes += len(raw)
            request = canonical(case['request'])+b'\n'
            raw = artifact(record['request'], identifier+'-request.json', 256*1024)
            need(raw == request, 'complete retained request+LF'); request_bytes += len(raw)
            same(dict(bytes=len(raw), blob=blob(raw), sha256=hashlib.sha256(raw).hexdigest()), case['request_framing'], 'manual request framing')
            raw = artifact(record['stdin'], identifier+'-stdin.bin', 2*1024*1024); stdin_images(raw, case['request'], data); stdin_bytes += len(raw)
            argv = record['argv']; need(type(argv) is list and len(argv) == 6 and type(argv[-1]) is str, 'fixed worker argv shape')
            need((len(argv[-1].encode()), blob(argv[-1].encode())) == (2832, '66bd5828055acbf9fdb9284098aacdc366db9a76'), 'fixed launcher object')
            same(argv[:-1], [ROOT+'/.venv/bin/python', '-I', '-S', '-B', '-c'], 'fixed worker invocation')
            same([record['actual_argv'], record['cwd'], record['environment']], [argv, str(Path(case['source']).parent), ENV], 'actual worker options')
        if drift:
            expected_error = dict(type=case['expected']['exception'], reason=case['expected'].get('reason', case['expected'].get('message')))
            same(record['expected_exception'], expected_error, 'exact final drift cause')
            transition = case['intervention']; post = data['inputs'][transition['after']]['utf8'].encode()
            need(artifact(record['post_input'], identifier+'-post-input.bin', 65536) == post, 'exact retained LF post state')
            historical(record['post_identity'], len(post), owned=True)
            same([record['post_input']['bytes'], record['post_input']['blob']],
                 [record['post_identity']['bytes'], record['post_identity']['blob']], 'post receipt/input byte association')
        else:
            raw = artifact(record['legacyreply'], identifier+'-legacyreply.json', 1024*1024); legacy = strict(raw)
            same({k:legacy[k] for k in case['expected']['legacy_fields']}, case['expected']['legacy_fields'], 'frozen ordinary legacy invariants')
            need(not {'facts', 'dependencies', 'custody_basis', 'public_basis'} & set(legacy), 'no internal facts/basis in legacyreply')
            if worker:need(artifact(record['facts'], identifier+'-facts.json', 16384) == canonical(data['exact_facts'])+b'\n', 'exact returned manual facts')
            else:need(all(k not in legacy for k in case['expected']['legacy_absent']), 'ordinary failure context suppressed')
        for field, reference in [('source', 'initial_source'), ('provider', 'initial_provider')]:
            path = case[field]; before = data['inputs'][case[reference]]['utf8'].encode(); after = before
            if drift and path == case['intervention']['path']:after = data['inputs'][case['intervention']['after']]['utf8'].encode()
            initial[path] = before; final[path] = after
            relative = str(Path(path).relative_to(CASE)); final_bytes[relative] = after
            need(read(root/'case'/relative, 65536) == after, 'complete copied final input differs')
            expected_dirs.update(str(p) for p in Path(path).parents if p == CASE or CASE in p.parents)
    same(sorted(report['initial_case_files']), sorted(initial), 'eight initial file records')
    same(sorted(report['final_case_files']), sorted(final), 'eight final file records')
    for path, before in initial.items():
        old, new = report['initial_case_files'][path], report['final_case_files'][path]
        historical(old, len(before), owned=True); historical(new, len(final[path]), owned=True)
        same([old['blob'], new['blob']], [blob(before), blob(final[path])], 'initial/final byte facts')
        if before == final[path]:same(old, new, 'unchanged historical input identity')
        else:
            need(new['identity'][:2] == old['identity'][:2] and new['identity'][5] == old['identity'][5]
                 and len(final[path]) == len(before)+1 and final[path] == before+b'\n', 'exact owned LF identity transition')
            case = next(c for c in data['records'] if c['intervention'] and c['intervention']['path'] == path)
            same(new, report['cases'][IDS.index(case['id'])]['post_identity'], 'final/post identity association')
    same(sorted(report['initial_case_directories']), sorted(expected_dirs), 'fourteen historical directory records')
    for ident in report['initial_case_directories'].values():
        need(type(ident) is list and len(ident) == 3 and all(type(n) is int for n in ident)
             and stat.S_ISDIR(ident[2]) and stat.S_IMODE(ident[2]) == 0o700, 'historical directory identity')
    same(regular_tree(run)[1], sorted(['.', *expected_names]), 'closed run34 membership')
    case_nodes = set(final_bytes) | {str(Path(p).relative_to(CASE)) for p in expected_dirs}
    same(regular_tree(root/'case')[1], sorted(case_nodes), 'closed case8 membership')
    same([worker_bytes, stdin_bytes, request_bytes, host_bytes], [27888, 2723277, 1809, 18862], 'complete raw byte totals')
    same(review['raw_bytes'], dict(worker_stdout=worker_bytes, worker_stderr=0, worker_stdin=stdin_bytes,
         retained_request=request_bytes, host_stdout=host_bytes, host_stderr=0), 'Root review byte recount')
    return dict(status='passed-saved-owned-join', source_revision=REVISION, join_records=4, full_worker_frames=3,
        complete_host_snapshots=8, final_case_files=8, run_files=len(expected_names), guards=10,
        worker_reported_observations=6, independent_worker_inner_count=None, worker_stdout_bytes=worker_bytes,
        stdin_bytes=stdin_bytes, retained_request_bytes=request_bytes, host_stdout_bytes=host_bytes,
        identity_scope='historical records only; copied inodes/modes not asserted original', target_imports_replays=0)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__); parser.add_argument('--evidence', type=Path, required=True)
    args = parser.parse_args()
    try:print(json.dumps(inspect(args.evidence), indent=2))
    except (SavedError, OSError, ValueError, KeyError, TypeError, UnicodeError, RecursionError) as error:
        print(json.dumps(dict(status='failed-saved-inspection', type=type(error).__name__, reason=str(error))), file=sys.stderr)
        raise SystemExit(1)
