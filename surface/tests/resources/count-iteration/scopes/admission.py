#!/usr/bin/env python3
"""Frozen R2 admission receiver. No Reference/native/runtime or cost stage."""
import argparse
from copy import deepcopy
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import stat
import sys

sys.dont_write_bytecode = True
ROOT = next(p for p in Path(__file__).resolve().parents
            if (p / 'AGENTS.md').is_file() and (p / 'surface/vive').is_file())
PUBLIC = 'surface/tests/resources/count-iteration/scopes/admission.py'
PACKET = 'surface/tests/resources/count-iteration/scopes/'
FREEZE = 'f3cb7d33855962721d2688f31f51b149fbf98efc'
PROVIDERS = 'd36702a1ae9e5620c516fc8e87aa2e2b0776ca2d'
ADDITIONS = 'efd1f1aab842eac7f785db048dfd2630e1da3c73'
READER = '7a9aa1b858579e54110695b1252e3bf868365551'
READER_PATH = 'surface/tests/resources/count-iteration/preserved/provider.vive'
CORE_BUILD = 'b9856e35ba97a1109aade6c564c20d1576bc0a89'
CORE_TREE = '35c477e36eb97ba587b1a1729385b50a2d89c241'
CORE_DELTA_REVIEW = 'd9cefe1b98b08d908433bfe20e99a087be62404a'
CORE_DELTA_PATHS = ['core/spec/SPEC.html', 'core/spec/SPEC.md',
    *['core/tests/integration/host_text/' + name for name in
      ('README.md', 'check.py', 'driver.rs', 'equal.vive', 'record.vive', 'record_driver.rs')]]
TARGETS = ['Vive', 'vive', 'nativeC', 'nativeRust', 'nativeOwn', 'declarations']
MODULES = {
    'policy.vive.in': ('policy',), 'reader.vive.in': ('run', 'early'),
    'worker.vive.in': ('via_worker',),
    'terminals.vive.in': ('after_close', 'shadow', 'nested'), 'lease.vive.in': ('run',),
    'additions/assignment.vive.in': ('assign',),
    'additions/endpoint-guard.vive.in': ('endpoint',),
    'additions/captured-local.vive.in': ('capture',),
    'additions/disjoint-helper.vive.in': ('run',),
}
CODES = dict(zip(('N%02d' % n for n in range(1, 12)),
    ('S_RESOURCE', 'S_RESOURCE', 'S_RESOURCE', 'S_RESOURCE', 'S_SCOPE',
     'S_RESOURCE', 'S_TYPE', 'S_RESOURCE', 'S_LIBRARY', 'S_RESOURCE', 'S_CONTROL')))


def require(value, message):
    if not value:
        raise ValueError(message)


def decode(text):
    def pairs(items):
        result = {}
        for key, value in items:
            require(key not in result, 'duplicate JSON key')
            result[key] = value
        return result
    return json.loads(text, object_pairs_hook=pairs,
        parse_constant=lambda value: (_ for _ in ()).throw(ValueError('nonfinite JSON')))


def expand(text, policy):
    require(policy in ('keep', 'replace') and '@POLICY@' in text, 'invalid policy template')
    result = text.replace('@POLICY@', policy)
    require('@' not in result, 'unresolved template substitution')
    return result


def negatives(markdown, n09):
    """Only the literal transformations offered by the frozen REFUSALS.md."""
    blocks = re.findall(r'```vive\n(.*?)```', markdown, re.S)
    require(len(blocks) == 7, 'changed refusal header/body inventory')
    header = blocks[0]
    rows = {'N01': blocks[1], 'N04': blocks[2], 'N05': blocks[3],
            'N06': blocks[4], 'N08': blocks[5], 'N10': blocks[6]}
    require(rows['N01'].count('continue;') == 1 and
            rows['N06'].count('{ alias := h; }') == 1, 'changed refusal edit anchors')
    rows['N02'] = rows['N01'].replace('continue;', 'break;')
    rows['N03'] = rows['N01'].replace('continue;', '')
    rows['N07'] = rows['N06'].replace('{ alias := h; }',
        '{ h:Code := 0; done := close_reader(h)?; }')
    rows['N11'] = rows['N06'].replace('{ alias := h; }', '{ i = i; }')
    rows = {key: header + '\n' + value for key, value in rows.items()}
    # The separately frozen matched-provider template materializes N09's role.
    rows['N09'] = n09
    require(set(rows) == set(CODES), 'missing N01..N11 source')
    return rows


def fixture_inventory(read):
    """read(revision, path) returns exact frozen bytes; no compiler import."""
    result = {}
    for path, entries in MODULES.items():
        revision = ADDITIONS if path.startswith('additions/') else FREEZE
        result[path] = dict(text=read(revision, PACKET + path).decode(), entries=entries,
                            revision=revision, provider='lease' if path == 'lease.vive.in' else 'reader')
    manual = negatives(read(FREEZE, PACKET + 'REFUSALS.md').decode(),
        read(PROVIDERS, PACKET + 'providers/n09-count.vive.in').decode())
    units = []
    for policy in ('keep', 'replace'):
        for name, row in result.items():
            units.append(dict(id=name.removesuffix('.vive.in').replace('/', '-') + '-' + policy,
                text=expand(row['text'], policy), entries=list(row['entries']), provider=row['provider'],
                category='eligible', code=None, origin=[row['revision'], PACKET + name]))
        for ident in sorted(manual):
            units.append(dict(id=ident + '-' + policy, text=expand(manual[ident], policy),
                entries=['run'], provider='retained' if ident == 'N09' else 'reader',
                category='negative', code=CODES[ident], origin=['manual-REFUSALS', ident]))
        unused = decode(read(ADDITIONS, PACKET + 'additions/refusals.json').decode())['cases']
        require([r['id'].split('-')[0] for r in unused] == ['U01', 'U02', 'U03'], 'changed unused-marker cases')
        for row in unused:
            require(row['code'] == 'S_SCOPE' and row['future_marker_span'] == dict(line=12, column=5),
                    'changed marker diagnostic contract')
            name = 'additions/' + row['source']
            units.append(dict(id=row['id'] + '-' + policy,
                text=expand(read(ADDITIONS, PACKET + name).decode(), policy), entries=['run'],
                provider='reader', category='marker', code='S_SCOPE', origin=[ADDITIONS, PACKET + name]))
        bad = expand(read(PROVIDERS, PACKET + 'providers/n09-no-count.vive.in').decode(), policy)
        require(bad.count('refuse_close_reader') == 3, 'changed no-count role control')
        for label, text, code in [('bad', bad, 'S_LIBRARY'),
                ('good', bad.replace('refuse_close_reader', 'close_reader'), None)]:
            units.append(dict(id='no-count-role-' + label + '-' + policy, text=text, entries=['run'],
                provider='retained', category='role-' + label, code=code,
                origin=[PROVIDERS, PACKET + 'providers/n09-no-count.vive.in']))
    require(len(units) == 50 and len({u['id'] for u in units}) == 50, 'changed source inventory')
    require(sum(u['category'] == 'eligible' for u in units) == 18 and
        sum(len(u['entries']) for u in units if u['category'] == 'eligible') == 24,
        'changed nine-module/twelve-entry grouping')
    return units


def expected_code(unit, phase):
    require(phase in ('baseline', 'candidate'), 'unknown phase')
    if unit['category'].startswith('role-'):
        return unit['code']
    return 'S_SCOPE' if phase == 'baseline' else unit['code']


def public_api(text, entries):
    """Independent declaration codec for these closed literal templates only."""
    module = re.search(r'\bmodule\s+([A-Za-z_][A-Za-z_0-9]*);', text).group(1)
    domains = {name: [int(low), int(high)] for name, low, high in
               re.findall(r'\bdomain\s+(\w+)\s*=\s*(\d+)\s*\.\.\s*(\d+)\s*;', text)}
    functions = {}
    for name, parameters, good, bad in re.findall(
            r'\bpub\s+(\w+)\(([^)]*)\)\s*->\s*Result\[(\w+),(\w+)\]', text):
        params = [] if not parameters.strip() else [p.strip().split(':') for p in parameters.split(',')]
        require(all(len(p) == 2 for p in params), 'unexpected public parameter shape')
        functions[name] = dict(parameters=params, result={'Result': [good, bad]})
    require(set(functions) == set(entries), 'changed literal public declaration inventory')
    return dict(profile='scalar-0', module=module, domains=domains, functions=functions)


def build_provenance(value):
    require(value.get('status') == 'built-current-integrated-Core' and
        value.get('source_revision') == value.get('actual_core_tools_built_from') == CORE_BUILD and
        value.get('core_tree') == CORE_TREE and value.get('targets') == TARGETS and
        value.get('failures') == [], 'invalid actual Core build provenance')
    commands = value.get('commands', [])
    require([c.get('target') for c in commands] == TARGETS and all(
        c.get('outcome') == 'completed' and type(c.get('returncode')) is int and c['returncode'] == 0 and
        c.get('argv', [])[-2:] == ['build', c.get('target')]
        for c in commands), 'incomplete actual Core build targets')


def validate_outcome(spec, actual):
    """Pure stream/publication checks; actual file observations are captured by receiver."""
    require(actual.get('outcome') == 'completed' and type(actual.get('returncode')) is int,
            'missing completed actor')
    require(actual['returncode'] == (2 if spec.get('code') else 0), 'wrong actor exit')
    if spec.get('code'):
        require(actual['stdout'] == '', 'refusal wrote stdout')
        diagnostic = decode(actual['stderr'])
        require(diagnostic['status'] == 'rejected' and
            diagnostic['diagnostic']['code'] == spec['code'], 'wrong specific diagnostic')
        d = diagnostic['diagnostic']
        require(type(d.get('line')) is int and d['line'] > 0 and
            type(d.get('column')) is int and d['column'] > 0, 'missing diagnostic span')
        if spec.get('anchor'):
            require([d['line'], d['column']] == spec['anchor'], 'diagnostic at wrong token')
        require(not actual['products'], 'refused actor published output/map')
    else:
        require(actual['stderr'] == '', 'successful actor stderr')
        if spec['kind'] == 'emit':
            require(actual['stdout'] == '' and len(actual['products']) == 2 and
                all(p['regular'] and p['size'] > 0 for p in actual['products']), 'missing Core/map publication')
        elif spec['kind'] in ('api', 'check', 'snapshot'):
            require(isinstance(decode(actual['stdout']), dict), 'missing JSON success')
        elif spec['kind'] == 'core-check':
            require(actual['stdout'].startswith('checked '), 'missing actual Core admission')


def seal(data, plan):
    require(data['phase'] in ('baseline', 'candidate') and re.fullmatch('[0-9a-f]{40}', data['source_revision']),
            'missing immutable producing Source revision')
    build_provenance(data['core_build_report'])
    require(data['core_tools_built_from'] == CORE_BUILD and data['runtime_attempted'] is False,
            'changed tool/runtime provenance')
    require(data.get('core_source_review', {}).get('revision') == data['source_revision'] and
        data['core_source_review'].get('paths') == CORE_DELTA_PATHS, 'missing exact Core source delta review')
    require(len(data.get('tool_files', {})) == 8 and all(
        len(facts) == 5 and all(type(n) is int for n in facts)
        for facts in data['tool_files'].values()), 'missing actual tool identities')
    require(data['planned_actors'] == plan and [c['id'] for c in data['commands']] == [s['id'] for s in plan],
            'missing/extra/reordered actor')
    require(data['unit_ids'] == sorted({s['unit'] for s in plan if s.get('unit')}), 'missing case')
    require(data['first_failure'] is None and data['failures'] == [] and
        data['counts'] == {kind: sum(s['kind'] == kind for s in plan) for kind in {s['kind'] for s in plan}},
        'failure or changed actor counts')
    for spec, actual in zip(plan, data['commands']):
        require(actual['argv'] == spec['argv'] and actual['code'] == spec.get('code'), 'actor declaration changed')
        validate_outcome(spec, actual)
    return True


class Receiver:
    def __init__(self, args, processes):
        self.args, self.processes = args, processes
        self.out = args.artifacts.absolute()
        require(self.out.resolve() == self.out and self.out.is_relative_to(ROOT / '.local') and
            not self.out.exists() and not self.out.is_symlink(), 'require fresh canonical ignored .local output')
        self.out.mkdir(mode=0o700, parents=False)
        self.data = dict(format='count-scope-admission-1', status='preflight', phase=args.phase,
            source_revision=args.source_revision, core_tools_built_from=args.core_tools_built_from,
            fixture_revisions=dict(semantic=FREEZE, providers=PROVIDERS, additions=ADDITIONS, reader=READER),
            runtime_attempted=False, commands=[], git_commands=[], guards=[], planned_actors=[],
            unit_ids=[], counts={}, files=[], failures=[], first_failure=None,
            limits='Admission/API/emission and checked Core snapshots only. No Reference/native/provider '
                   'behavior, physical identity, selected-payload injection, token or runtime claim.')
        self.protected, self.tools = {}, {}
        self.save()

    def save(self):
        temporary = self.out / 'report.json.new'
        temporary.write_text(json.dumps(self.data, indent=2, allow_nan=False) + '\n')
        temporary.replace(self.out / 'report.json')

    def git(self, *args):
        result = self.processes.run_process(['git', *args], cwd=ROOT, timeout=30)
        self.data['git_commands'].append(dict(argv=['git', *args], returncode=result.returncode,
            stdout=result.stdout, stderr=result.stderr))
        require(result.returncode == 0, 'Git provenance command failed')
        return result.stdout

    def frozen(self, revision, path):
        data = self.git('show', revision + ':' + path).encode()
        require((ROOT / path).read_bytes() == data, 'frozen fixture changed: ' + path)
        return data

    def retain(self, path, data):
        require(not path.exists() and not path.is_symlink(), 'preexisting input/product')
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        self.protected[path] = data
        self.data['files'].append(dict(path=str(path), bytes=len(data)))

    @staticmethod
    def identity(path):
        s = path.stat()
        require(stat.S_ISREG(s.st_mode), 'tool is not regular')
        return [s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, stat.S_IMODE(s.st_mode)]

    def guard(self, label):
        require(self.git('rev-parse', 'HEAD').strip() == self.args.source_revision, 'HEAD changed')
        require(self.git('status', '--porcelain', '--untracked-files=all') == '', 'source changed')
        require(not (ROOT / 'surface/__init__.py').exists() and
            not (ROOT / 'surface/__init__.py').is_symlink(), 'unexpected Surface namespace initializer')
        for path, facts in self.tools.items():
            require(self.identity(path) == facts, 'actual tool identity changed')
        for path, data in self.protected.items():
            require(path.resolve() == path and path.is_file() and path.read_bytes() == data, 'protected input changed')
        self.data['guards'].append(label)

    def prepare(self):
        require(Path(__file__).resolve() == ROOT / PUBLIC, 'promote receiver before producing qualification')
        require(self.args.core_tools_built_from == CORE_BUILD, 'wrong actual Core pin')
        require(re.fullmatch('[0-9a-f]{40}', self.args.source_revision) and
            self.args.core_source_review == self.args.source_revision,
            'explicit owner review must name exact producing Source revision')
        self.git('check-ignore', '--quiet', str(self.out))
        receipt = self.args.core_build_report.absolute()
        require(receipt.resolve() == receipt and receipt.is_file(), 'redirected/missing build receipt')
        raw = receipt.read_bytes()
        build = decode(raw.decode()); build_provenance(build)
        require(self.git('rev-parse', CORE_BUILD + ':core').strip() == CORE_TREE,
                'actual build Core tree does not match Git')
        self.data['core_build_report'] = build
        self.data['core_build_report_path'] = str(receipt)
        self.protected[receipt] = raw
        paths = [Path(sys.executable), self.args.lake.absolute(), self.args.lake.absolute().parent / 'lean']
        paths += [ROOT / 'core/.lake/build/bin' / name for name in TARGETS[1:]]
        for path in paths:
            require(os.access(path, os.X_OK), 'required actual tool unavailable')
            self.tools[path] = self.identity(path)
        self.data['tool_files'] = {str(p): f for p, f in self.tools.items()}
        self.guard('preflight')
        paths = self.git('diff', '--name-only', CORE_BUILD, self.args.source_revision, '--', 'core').splitlines()
        require(paths == CORE_DELTA_PATHS, 'unreviewed Core implementation/source delta')
        for path in CORE_DELTA_PATHS[2:]:
            require(self.git('rev-parse', self.args.source_revision + ':' + path).strip() ==
                self.git('rev-parse', CORE_DELTA_REVIEW + ':' + path).strip(), 'Core host-text fixture changed')
        diff = self.git('diff', CORE_BUILD, self.args.source_revision, '--', 'core').encode()
        self.retain(self.out / 'reviewed-Core-delta.patch', diff)
        self.data['core_source_review'] = dict(revision=self.args.core_source_review, paths=paths,
            basis='Owner-reviewed exact source delta; only paired spec docs and pinned host-text tests. '
                  'Actual tools remain b985, not relabeled as rebuilt at producing Source.')
        self.units = fixture_inventory(self.frozen)
        providers = {'reader': self.frozen(READER, READER_PATH),
            'lease': self.frozen(PROVIDERS, PACKET + 'providers/lease.vive'),
            'retained': self.frozen(PROVIDERS, PACKET + 'providers/retained.vive')}
        self.providers = {}
        for name, text in providers.items():
            path = self.out / 'providers' / (name + '.vive')
            self.retain(path, text); self.providers[name] = path
        for unit in self.units:
            unit['api'] = public_api(unit['text'], unit['entries'])
            unit['source'] = self.out / 'sources' / (unit['id'] + '.vive')
            self.retain(unit['source'], unit['text'].encode())
        self.plan = self.make_plan()
        self.data.update(planned_actors=self.plan, unit_ids=sorted(u['id'] for u in self.units), status='running',
            source_inventory=[{key: u[key] for key in ('id', 'entries', 'provider', 'category', 'code', 'origin')}
                              for u in self.units])
        self.save()

    def make_plan(self):
        plan = []
        def add(ident, kind, argv, **more):
            plan.append(dict(id=ident, kind=kind, argv=list(map(str, argv)), **more))
        core = ROOT / 'core/.lake/build/bin'
        for name, provider in self.providers.items():
            add('provider-' + name + '-check', 'core-check', [core / 'vive', 'check', provider], provider=name)
            add('provider-' + name + '-snapshot', 'snapshot', [core / 'declarations', '--snapshot', provider],
                provider=name, subject=str(provider))
        for unit in self.units:
            ident = unit['id']; code = expected_code(unit, self.args.phase)
            common = [sys.executable, ROOT / 'surface/vive']
            options = ['--core-library', self.providers[unit['provider']], '--lake', self.args.lake,
                       '--core-query', 'compiled']
            anchor = None
            if unit['category'] == 'marker':
                if self.args.phase == 'candidate': anchor = [12, 5]
                else:
                    line, text = next((i, t) for i, t in enumerate(unit['text'].splitlines(), 1) if 'for ' in t)
                    anchor = [line, text.index('for ') + 1]
            for kind in ('check', 'api'):
                add(ident + '-' + kind, kind, [*common, kind, unit['source'], *options],
                    unit=ident, code=code, anchor=anchor)
            for entry in unit['entries']:
                for style in ('inline', 'shared'):
                    base = self.out / 'products' / (ident + '-' + entry + '-' + style)
                    base.parent.mkdir(exist_ok=True)
                    output, mapping = base.with_suffix('.vive'), base.with_suffix('.map.json')
                    add(base.name, 'emit', [*common, 'emit-core-export', unit['source'], '--entry', entry,
                        '--calls', style, '--output', output, '--map', mapping, *options],
                        unit=ident, code=code, anchor=anchor, output=str(output), mapping=str(mapping), entry=entry)
                    if code is None:
                        add(base.name + '-Core-check', 'core-check', [core / 'vive', 'check', output], unit=ident)
                        add(base.name + '-Core-snapshot', 'snapshot', [core / 'declarations', '--snapshot', output],
                            unit=ident, subject=str(output), provider=unit['provider'], entry=entry)
        return plan

    def actor(self, spec):
        self.guard('before:' + spec['id'])
        outputs = [Path(spec[k]) for k in ('output', 'mapping') if k in spec]
        require(all(not p.exists() and not p.is_symlink() for p in outputs), 'output already exists')
        actual = dict(id=spec['id'], argv=spec['argv'], code=spec.get('code'), outcome='attempted', products=[])
        self.data['commands'].append(actual); self.save()
        try:
            result = self.processes.run_process(spec['argv'], cwd=ROOT, timeout=300,
                env={**os.environ, 'PYTHONDONTWRITEBYTECODE': '1',
                     'PATH': str(self.args.lake.absolute().parent) + os.pathsep + os.environ.get('PATH', '')})
        except BaseException as error:
            actual.update(outcome='exception', message=str(error),
                stdout=getattr(error, 'stdout', '') or '', stderr=getattr(error, 'stderr', '') or '')
            self.save(); raise
        actual.update(outcome='completed', returncode=result.returncode, stdout=result.stdout, stderr=result.stderr)
        for path in outputs:
            if path.exists() or path.is_symlink():
                actual['products'].append(dict(path=str(path), regular=path.is_file() and not path.is_symlink(),
                    size=path.lstat().st_size))
        self.save(); self.guard('after:' + spec['id'])
        validate_outcome(spec, actual)
        if not spec.get('code'):
            self.validate_product(spec, actual)
        self.data['counts'][spec['kind']] = self.data['counts'].get(spec['kind'], 0) + 1
        self.save()

    def validate_product(self, spec, actual):
        unit = next((u for u in self.units if u['id'] == spec.get('unit')), None)
        if spec['kind'] == 'check':
            require(decode(actual['stdout']).get('status') == 'checked', 'Source check did not admit')
        elif spec['kind'] == 'api':
            value = decode(actual['stdout'])
            fingerprint = value.pop('fingerprint')
            require(value == unit['api'], 'wrong independently declared public API')
            require(fingerprint == hashlib.sha256(json.dumps(value, sort_keys=True, separators=(',', ':')).encode()).hexdigest(),
                    'malformed API fingerprint')
        elif spec['kind'] == 'emit':
            output, mapping = Path(spec['output']), Path(spec['mapping'])
            text = output.read_text(); value = decode(mapping.read_text())
            require(value['source'] == unit['source'].name and value['mappings'] and all(
                type(r['core_line']) is int and 1 <= r['core_line'] <= len(text.splitlines()) and
                type(r['line']) is int and r['line'] > 0 and type(r['column']) is int and r['column'] > 0
                for r in value['mappings']), 'missing authored source map')
            self.protected[output] = output.read_bytes(); self.protected[mapping] = mapping.read_bytes()
        elif spec['kind'] == 'snapshot':
            value = decode(actual['stdout']); subject = Path(spec['subject'])
            expected = {str(subject): subject.read_text()}
            if unit: expected[str(self.providers[unit['provider']])] = self.providers[unit['provider']].read_text()
            require(value['version'] == 1 and value['entry'] == str(subject) and
                len(value['sources']) == len(expected) and dict(value['sources']) == expected,
                'snapshot not bound to exact retained source closure')
            procedures = value['interface']['procedures']
            if unit:
                root = next(p for p in procedures if p['name'] == 'surface_export')
                formals = root['formals']
                arity = len(unit['api']['functions'][spec['entry']]['parameters'])
                require(all(f['ty'] == dict(kind='word') for f in formals) and len(formals) == arity + 2 and
                    [(f['entry'], f['ok'], f['err']) for f in formals[-2:]] == [(False, True, False)] * 2 and
                    all((f['entry'], f['ok'], f['err']) == (True, True, True) for f in formals[:-2]),
                    'changed callable two-word Result ABI')
            else:
                names = ('acquire_lease', 'pulse_lease', 'release_lease') if spec['provider'] == 'lease' else (
                    'open_reader', 'read_reader', 'close_reader')
                for name, occupancy in zip(names, [(False, True, False), (True, True, True), (True, False, False)]):
                    p = next(p for p in procedures if p['name'] == name)
                    owner = p['formals'][0]
                    nominal = 'Lease' if spec['provider'] == 'lease' else 'Reader'
                    require(owner['ty'] == dict(kind='nominal', name=nominal, arguments=[]) and
                        tuple(owner[k] for k in ('entry', 'ok', 'err')) == occupancy and len(p['formals']) == 2 and
                        p['formals'][1]['ty'] == dict(kind='word') and
                        tuple(p['formals'][1][k] for k in ('entry', 'ok', 'err')) == (False, True, True),
                        'provider owner/data role changed')
                n = next(n for n in value['interface']['nominals'] if n['name'] == nominal)
                require(n['resource'] is True and n['hostOwned'] is False and n['constructible'] is False and
                    n['params'] == [] and n['fields'] == [] and n.get('anchor') is None, 'provider nominal is not opaque ordinary resource')
                if spec['provider'] == 'retained':
                    p = next(p for p in procedures if p['name'] == 'refuse_close_reader')
                    require(len(p['formals']) == 2 and
                        p['formals'][0]['ty'] == dict(kind='nominal', name='Reader', arguments=[]) and
                        tuple(p['formals'][0][k] for k in ('entry', 'ok', 'err')) == (True, False, True) and
                        p['formals'][1]['ty'] == dict(kind='word') and
                        tuple(p['formals'][1][k] for k in ('entry', 'ok', 'err')) == (False, True, True),
                            'retained refusal provider did not establish matched bad take')


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--phase', choices=['baseline', 'candidate'], required=True)
    parser.add_argument('--source-revision', required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--core-build-report', type=Path, required=True)
    parser.add_argument('--core-source-review', required=True,
        help='exact producing Source revision explicitly reviewed against b985 Core sources')
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--artifacts', type=Path, required=True)
    args = parser.parse_args(argv)
    spec = importlib.util.spec_from_file_location('vive_r2_admission_processes', ROOT / 'surface/tests/cross_layer/processes.py')
    processes = importlib.util.module_from_spec(spec); spec.loader.exec_module(processes)
    receiver = Receiver(args, processes)
    try:
        stage = 'preflight'
        receiver.prepare()
        for actor in receiver.plan:
            stage = actor['id']
            receiver.actor(actor)
        stage = 'final-seal'
        receiver.guard('complete')
        seal(receiver.data, receiver.plan)
        receiver.data['status'] = 'passed-' + args.phase + '-admission-only'
    except BaseException as error:
        failure = dict(stage=stage, type=type(error).__name__, message=str(error))
        receiver.data['first_failure'] = failure
        receiver.data['failures'].append(failure)
        receiver.data['status'] = 'failed-' + args.phase + '-admission-only'
        receiver.save()
        raise
    receiver.save()
    print(receiver.out / 'report.json')


if __name__ == '__main__':
    main()
