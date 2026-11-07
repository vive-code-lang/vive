# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Independent A176 saved consistency only; never imports a campaign or compiler."""
import argparse
from collections import Counter
import hashlib
import json
import math
from pathlib import Path
import re
import stat
import sys

sys.dont_write_bytecode = True
PRODUCER = '039b41e5f1dfff5bf768fad16ef284473e7ec398'
REPORT = 'ca7602a09138e84bed65abda52df45ebef08c8c0'
OBS = '070a4dd0688bc4d2f5dad8067c653bb7f6a0f6dc'
COUNTS = dict(check=62, snapshot=6, denial=12, export=4, build=8, Reference=28, native=56)

def need(value, reason):
    if not value:
        raise ValueError(reason)

def same(a, b, reason):
    def equal(x, y):
        if type(x) is not type(y):
            return False
        if isinstance(x, dict):
            return x.keys() == y.keys() and all(equal(x[k], y[k]) for k in x)
        if isinstance(x, list):
            return len(x) == len(y) and all(equal(i, j) for i, j in zip(x, y))
        return x == y
    need(equal(a, b), reason)

def blob(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()

def decode(raw, metadata=False):
    def pairs(rows):
        result = {}
        for k, v in rows:
            need(k not in result, 'duplicate JSON key'); result[k] = v
        return result
    def fractional(s):
        need(metadata and math.isfinite(float(s)), 'fractional observation'); return float(s)
    def bad(s):
        raise ValueError('nonfinite JSON: ' + s)
    return json.loads(raw, object_pairs_hook=pairs, parse_float=fractional, parse_constant=bad)

def observation(raw, expected):
    need(type(raw) is bytes and raw.endswith(b'\n') and raw.count(b'\n') == 1, 'one LF observation')
    same(decode(raw), expected, 'complete manual observation including physical/sentinel/events')

def inspect(artifacts, origin, root):
    need(artifacts.is_absolute() and artifacts.resolve() == artifacts and artifacts.is_dir(), 'canonical selected artifacts')
    def selected(relative):
        need(not relative.is_absolute() and '..' not in relative.parts, 'unsafe selected path')
        p = artifacts
        for part in relative.parts:
            p = p / part
            need(not p.is_symlink(), 'symlink selected path')
        return p
    def read(relative):
        p = selected(Path(relative)); before = p.lstat()
        need(stat.S_ISREG(before.st_mode), 'nonregular selected file')
        raw = p.read_bytes(); after = p.lstat()
        same([before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns, before.st_ctime_ns, before.st_mode],
             [after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns, after.st_ctime_ns, after.st_mode], 'changed while read')
        return raw
    def relative(path):
        p = Path(path); need(p.is_absolute() and str(p) == path, 'recorded path shape')
        return p.relative_to(origin)
    raw = read('report.json'); d = decode(raw, True)
    need(len(raw) == 965956 and blob(raw) == REPORT, 'Root-selected completed report bytes')
    same([d['schema'], d['source_revision'], d['status'], d['first_failure'], d['failures'], d['remaining_outputs']],
         ['A-recovery-runtime/1', PRODUCER, 'passed-finite-A-recovery-runtime', None, [], []], 'complete producer envelope')
    same([d[k] for k in ('completed_actors', 'validated_actors', 'Reference', 'native', 'retired_outputs', 'Source_commands', 'model_requests')],
         [176, 176, 28, 56, 8, 0, 0], 'finite completion counts')
    same(d['expected_counts'], COUNTS, 'manual actor counts')
    files = {}; need(len(d['files']) == 484, '484 retained records')
    for f in d['files']:
        rel = relative(f['path']); need(rel not in files, 'duplicate retained path'); files[rel] = f
        data = read(rel)
        same([len(data), blob(data), hashlib.sha256(data).hexdigest()], [f['bytes'], f['blob'], f['sha256']], 'retained bytes: ' + str(rel))
        need(len(f['identity']) == 6 and all(type(v) is int for v in f['identity']), 'identity6 types')
        same([len(data), stat.S_IMODE(selected(rel).stat().st_mode)], [f['identity'][2], stat.S_IMODE(f['identity'][5])], 'retained size/mode')
    actual = set()
    for p in artifacts.rglob('*'):
        need(not p.is_symlink(), 'physical inventory symlink')
        if p.is_file(): actual.add(p.relative_to(artifacts))
        else: need(p.is_dir(), 'physical inventory special node')
    same(actual, set(files) | {Path('report.json')}, 'exact485 physical files')
    ob = read('packet/OBSERVATIONS.json'); same(blob(ob), OBS, 'independent observation packet')
    rows = decode(ob)['rows']; same([r['id'].split('-')[0] for r in rows],
         ['R%02d' % n for n in range(1, 11)] + ['N01', 'A01', 'A02', 'A03'], 'manual14 order')
    tools = {k: str(root / v) for k, v in dict(python='.venv/bin/python', lake='.local/spec-tools/lean-4.19.0-linux/bin/lake',
             lean='.local/spec-tools/lean-4.19.0-linux/bin/lean', vive='core/.lake/build/bin/vive',
             declarations='core/.lake/build/bin/declarations', nativeC='core/.lake/build/bin/nativeC', packageCore='core/.lake/build/bin/packageCore').items()}
    tools['cc'] = '/usr/sbin/clang'; same(d['tools'], tools, 'selected logical tools')
    env = dict(HOME='/home/shahzad', LANG='en_US.UTF-8', PATH=str(root / '.local/spec-tools/lean-4.19.0-linux/bin') + ':/usr/sbin:/usr/bin:/bin',
               LC_ALL='C.UTF-8', TZ='UTC', LEAN_NUM_THREADS='1', PYTHONDONTWRITEBYTECODE='1')
    same(d['environment'], env, 'selected environment'); plan = []; expected_observations = []; binaries = []
    provider = str(origin / 'Core/provider.vive')
    def add(label, kind, argv, **fields):
        plan.append(dict(label=label, kind=kind, **fields, argv=argv, cwd=str(root / 'core') if kind == 'Reference' else str(root),
                         timeout=300 if kind in ('Reference', 'build') else 180, environment=env))
    def checked(label, subject, kind='check', **fields):
        add(label, kind, [tools['vive'], 'check', subject] if kind == 'check' else [tools['declarations'], '--snapshot', subject], subject=subject, **fields)
    checked('provider-initial-check', provider); checked('provider-initial-snapshot', provider, 'snapshot')
    groups = [(name + '-' + style, name, style) for name in ('A-main', 'A-wrapper9') for style in ('inline', 'shared')]
    for group, name, style in groups:
        unit = origin / 'units' / group; core = str(unit / 'generated.vive')
        rs = [r for r in rows if r['edition'] == ('main' if name == 'A-main' else 'wrapper9-neighbor')]
        checked(group + '-check', core, group=group); checked(group + '-snapshot', core, 'snapshot', group=group)
        for n, r in enumerate(rs, 1):
            prefix = group + '-Ref-' + str(n); leaf = unit / 'Reference' / str(n)
            fields = dict(group=group, row=n, history=r['id'])
            checked(prefix + '-provider-check', str(leaf / 'provider.vive'), **fields)
            checked(prefix + '-client-check', str(leaf / 'client.vive'), **fields)
            add(prefix + '-observe', 'Reference', [tools['lake'], 'env', tools['lean'], '--run', str(root / 'surface/tests/results/Reference.lean'), str(leaf / 'client.vive'), 'surface_export', ','.join(map(str, r['inputs']))], **fields)
            expected_observations.append(dict(unit=group, history=r['id'], backend='Reference', mode=None, actual=r['expected_reference'], expected_packet_blob=OBS))
        export = [tools['nativeC'], 'export', core, 'surface_export', 'vive_r2_entry']
        for cause in ('missing', 'Source', 'importer'):
            grant = str(root / 'surface/tests/context/scoped-recovery/contraction' / (name + '.vive')) if cause == 'Source' else core
            add(group + '-deny-' + cause, 'denial', export + ([] if cause == 'missing' else ['--trust-foreign-module', grant]), group=group, cause=cause)
        add(group + '-export', 'export', export + ['--trust-foreign-module', provider], group=group)
        for mode in ('O0', 'O2'):
            binary = str(unit / ('native-' + mode)); binaries.append(binary)
            argv = [tools['cc'], '-std=c11', '-' + mode, '-Werror=implicit-function-declaration', '-Werror=incompatible-pointer-types', '-DVIVE_OBSERVER_REPORT', '-DVIVE_R2_INPUT_WORDS=1', '-I', str(root / 'core/runtime'), str(unit / 'unity.c'), '-o', binary]
            add(group + '-' + mode + '-build', 'build', argv, group=group, mode=mode, binary=binary)
            for n, r in enumerate(rs, 1):
                p = r['provider']; bs = p['bytes']
                args = [r['inputs'][0], 0, 0] + [int(p[k]) for k in ('open_refused', 'open_code', 'read_error_at', 'read_code', 'close_refused', 'close_code')] + [len(bs)] + bs + [0] * (3-len(bs))
                add(group + '-' + mode + '-' + str(n), 'native', [binary] + list(map(str, args)), group=group, mode=mode, row=n, history=r['id'], binary=binary)
                expected_observations.append(dict(unit=group, history=r['id'], backend='native', mode=mode, actual=r['expected_native_REPORT'], expected_packet_blob=OBS))
    checked('provider-final-check', provider); checked('provider-final-snapshot', provider, 'snapshot')
    same(d['planned'], plan, 'independent complete176 plan/argv')
    same(dict(Counter(x['kind'] for x in plan)), COUNTS, 'independent counts')
    same(d['observations'], expected_observations, 'all84 complete manual reported observations')
    need(len(d['commands']) == 176, '176 completed commands'); expected_by_key = {(x['unit'], x['history'], x['backend'], x['mode']): x['actual'] for x in expected_observations}
    for command, planned in zip(d['commands'], plan):
        same({k: command[k] for k in planned}, planned, 'actual command association')
        same([command['outcome'], command['validated'], command['returncode']], ['completed', True, 1 if command['kind'] == 'denial' else 0], 'completed command outcome')
        need(type(command['elapsed']) in (int, float) and command['elapsed'] >= 0, 'elapsed type')
        streams = []
        for channel in ('stdout', 'stderr'):
            f = command[channel]; rel = relative(f['path']); data = read(rel)
            same(rel, Path('commands') / command['label'] / (channel + '.bin'), 'exact raw stream association')
            need(rel in files, 'stream missing inventory'); same([len(data), blob(data)], [f['bytes'], f['blob']], 'raw stream bytes'); streams.append(data)
        out, err = streams; kind = command['kind']
        if kind == 'denial':
            expression = re.escape(command['argv'][2].encode()) + rb": foreign symbol '[^'\r\n]+' requires host trust for declaring module '" + re.escape(provider.encode()) + rb"'\n"
            need(out == b'' and re.fullmatch(expression, err) is not None, 'exact declaring-provider denial')
        else:
            need(err == b'', 'unexpected stderr')
            if kind in ('Reference', 'native'):
                key = (command['group'], command['history'], kind, command.get('mode')); observation(out, expected_by_key[key])
            elif kind == 'snapshot':
                saved = decode(read('snapshots/' + command['label'] + '.json')); same(decode(out), saved, 'complete snapshot raw/retained equality')
            elif kind == 'export':
                need(re.search(rb'bool\s+vive_r2_entry\s*\(\s*uint64_t\s+\w+\s*,\s*uint64_t\s*\*\s*\w+\s*,\s*uint64_t\s*\*\s*\w+\s*\)', out), 'typed Result2 physical signature')
            elif kind == 'check': need(out.startswith(b'checked '), 'ordinary check success')
            elif kind == 'build': need(out == b'', 'unexpected build stdout')
    same(d['current_tool_facts_initial'], d['current_tool_facts_final'], 'recorded initial/final tools')
    same([d['actual_build'], d['Core_tree']], ['b69645b1f8b7d5a3ac2365ecddbfcc3d18cdb32a', 'a4fe3933b83376b24e061ef6fb1be48155581293'], 'actual Core114 record')
    same(d['owned_outputs'], binaries, 'owned8 binary paths'); need(len(d['built_outputs']) == len(d['cleanup']) == 8, 'eight build/cleanup rows')
    for path, built, clean in zip(binaries, d['built_outputs'], d['cleanup']):
        same([built['path'], built['completed_build'], clean['path'], clean['built'], clean['removed'], clean['absent'], clean['consumers']], [path, True, path, built, True, True, []], 'exact built/retired association')
        need(not selected(relative(path)).exists(), 'retired output exists in selected tree')
    same(sum(x['built']['allocated_bytes'] for x in d['cleanup']), 212992, 'reported allocated retirement')
    same(d['reclaimed_allocated_bytes'], 212992, 'retirement total')
    return dict(status='passed-saved-A176-consistency', producer=PRODUCER, report_blob=REPORT, observations_blob=OBS,
                retained_files=484, complete_commands=176, Reference=28, native=56, exact_denials=12, retired_outputs=8,
                limits='Saved byte/mode/manual-record consistency; no execution authentication, current-tool replay, historical inode reconstruction, native proof or cost/performance claim.')

def main():
    p = argparse.ArgumentParser(); p.add_argument('--artifacts', required=True, type=Path); p.add_argument('--origin-run', required=True, type=Path)
    p.add_argument('--origin-root', required=True, type=Path); p.add_argument('--output', required=True, type=Path); a = p.parse_args()
    need(not a.output.exists(), 'fresh output required')
    def audit(event, args):
        if event in ('subprocess.Popen', 'os.system', 'os.fork', 'os.posix_spawn', 'os.kill', 'os.killpg', 'socket.connect') or event.startswith('os.exec'):
            raise RuntimeError('saved reader forbids execution/network/signals')
        if event == 'import' and args[0].split('.')[0] in ('surface', 'compiler'):
            raise RuntimeError('saved reader forbids Source import')
    sys.addaudithook(audit)
    try: result = inspect(a.artifacts, a.origin_run, a.origin_root); code = 0
    except Exception as e: result = dict(status='refused-saved-A176', error=type(e).__name__, reason=str(e)); code = 1
    raw = json.dumps(result, sort_keys=True, indent=2) + '\n'
    with a.output.open('x') as f: f.write(raw)
    print(raw, end=''); return code

if __name__ == '__main__':
    raise SystemExit(main())
