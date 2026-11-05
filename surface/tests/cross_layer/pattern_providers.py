#!/usr/bin/env python3
"""Qualify only four frozen provider-dependent pattern admission controls.

No Reference/native execution or generated client is part of this receiver.
Source check refreshes its existing declaration-query dependency through Lake.
The original scalar replay and its incomplete provider guards remain unchanged.
"""
import argparse
import json
import os
from pathlib import Path
import posixpath
import re
import stat
import sys
import time

ROOT = Path(__file__).resolve().parents[3]
CORE = ROOT / 'core'
PACKET = 'surface/tests/pattern-bindings/'
SOURCE_FREEZE = 'a320a980c74ef7dec5b3786f52967e47b9b23d36'
SETUP_FREEZE = '2aac05779dd66213bb6ae9e6c57740ab709630ed'
PROVIDERS = (
    'surface/tests/libraries/variant-results/provider.vive',
    'surface/tests/resources/owned/library.vive',
    'surface/tests/resources/exit-policy-foreign.vive',
    'surface/tests/resources/stored-choice/lossless/provider.vive',
)
IDS = ('resource-in-other-alternative', 'variant-provider-outcome',
       'using-in-unrelated-function', 'ambient-retained-owner-and-explicit-owner-context')
DEPENDENCIES = ('core', 'surface/compiler', 'surface/tools', 'surface/vive',
                PACKET.rstrip('/'), *PROVIDERS,
                'surface/tests/cross_layer/processes.py',
                'surface/tests/cross_layer/pattern_providers.py',
                'surface/__init__.py', 'surface/tests/__init__.py',
                'surface/tests/cross_layer/__init__.py')
sys.path.insert(0, str(ROOT))
from surface.tests.cross_layer.processes import run_process


def require(condition, message):
    if not condition:
        raise ValueError(message)


def same(actual, expected, message):
    require(json.dumps(actual, sort_keys=True) == json.dumps(expected, sort_keys=True), message)


def decode(text):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            require(key not in result, 'duplicate JSON field: ' + key)
            result[key] = value
        return result
    return json.loads(text, object_pairs_hook=unique,
                      parse_constant=lambda value: (_ for _ in ()).throw(ValueError('nonfinite JSON: ' + value)))


def contracts(read_blob):
    cases = decode(read_blob(SOURCE_FREEZE, PACKET + 'cases.json'))
    refusals = decode(read_blob(SOURCE_FREEZE, PACKET + 'rejections.json'))
    setup = decode(read_blob(SETUP_FREEZE, PACKET + 'setup-corrections.json'))
    same(setup['original_freeze'], SOURCE_FREEZE, 'wrong correction origin')
    corrections = {row['id']: row for row in setup['corrections']}
    same(sorted(corrections), sorted(IDS[i] for i in (0, 3)), 'wrong correction subjects')
    result = []
    for role, rows in (('refusal', refusals['cases']), ('admission-only', cases['admission_controls'])):
        for row in rows:
            effective = corrections.get(row['id'], row)
            if not effective.get('provider_fixture'):
                continue
            same(effective['expected'], row['expected'], 'correction changed expected admission')
            item = dict(id=row['id'], role=role, source=effective['source'],
                        provider=effective['provider_fixture'], expected=row['expected'])
            if row['id'] == IDS[2]:
                anchor = 'Ok(n) := make_scalar'
                require(item['source'].count(anchor) == 1, 'ambiguous frozen using candidate')
                offset = item['source'].index(anchor)
                item['location'] = dict(line=item['source'][:offset].count('\n') + 1,
                    column=offset - item['source'].rfind('\n', 0, offset))
            result.append(item)
    same([row['id'] for row in result], list(IDS), 'wrong focused subjects or order')
    return result


def closure(provider, read_source):
    """Read this fixture's literal imports; unsupported import forms fail closed."""
    texts, pending = {}, [provider]
    while pending:
        path = pending.pop()
        if path in texts:
            continue
        require(path in PROVIDERS or path.startswith('core/'), 'unguarded provider dependency: ' + path)
        require(len(texts) < 512, 'unexpectedly large provider closure')
        text = read_source(path)
        texts[path] = text
        for line in text.splitlines():
            if not re.match(r'^\s*import\b', line):
                continue
            match = re.fullmatch(r'\s*import\s+([^\s"\']+)\s*(?:#.*)?', line)
            require(match is not None, 'unsupported literal import in ' + path)
            child = posixpath.normpath(posixpath.join(posixpath.dirname(path), match[1]))
            pending.append(child)
    return texts


def file_state(path):
    info = path.lstat()
    require(stat.S_ISREG(info.st_mode), 'protected source is not a regular file: ' + str(path))
    return dict(mode=stat.S_IMODE(info.st_mode), hex=path.read_bytes().hex())


def snapshot_answer(raw, provider, texts):
    value = decode(raw)
    require(type(value) is dict and set(value) == {'version', 'entry', 'sources', 'interface'},
            'wrong checked snapshot envelope')
    require(type(value['version']) is int and value['version'] == 1, 'wrong snapshot version')
    same(value['entry'], str(ROOT / provider), 'wrong provider snapshot entry')
    rows = value['sources']
    require(type(rows) is list and all(type(row) is list and len(row) == 2 and
            all(type(part) is str for part in row) for row in rows), 'malformed source pairs')
    require(len({row[0] for row in rows}) == len(rows), 'duplicate snapshot source')
    same(dict(rows), {str(ROOT / path): text for path, text in texts.items()}, 'incomplete or changed provider closure')
    interface = value['interface']
    require(type(interface) is dict, 'missing checked interface')
    for key in ('nominals', 'procedures'):
        table = interface.get(key)
        require(type(table) is list and all(type(row) is dict and type(row.get('name')) is str
                for row in table), 'malformed checked ' + key)
        require(len({row['name'] for row in table}) == len(table), 'ambiguous checked ' + key)
    require(interface['procedures'], 'empty checked provider')
    for procedure in interface['procedures']:
        require(all(type(procedure.get(key)) is list for key in ('params','keyParams','orderParams','formals')),
                'missing checked procedure shape')
        for formal in procedure['formals']:
            require(type(formal) is dict and type(formal.get('name')) is str and
                    type(formal.get('ty')) is dict and type(formal['ty'].get('kind')) is str and
                    all(type(formal.get(key)) is bool for key in ('entry','ok','err')) and
                    'loanFrom' in formal and (formal['loanFrom'] is None or type(formal['loanFrom']) is str),
                    'malformed checked formal')
            require('valueInput' not in formal or type(formal['valueInput']) is bool, 'malformed valueInput flag')
    return value


def source_answer(row, item, source):
    require(type(row.get('returncode')) is int and row.get('outcome') == 'completed', 'incomplete Source actor')
    require(type(row.get('stdout')) is str and type(row.get('stderr')) is str, 'missing raw Source streams')
    if item['role'] == 'admission-only':
        require(row['returncode'] == 0 and row['stderr'] == '', 'Source admission failed')
        answer = decode(row['stdout'])
        same(answer, dict(status='checked', profile='scalar-0', functions=5, core_admission='not-run'),
             'wrong retained-owner Source admission')
    else:
        require(row['returncode'] == 2 and row['stdout'] == '', 'Source refusal did not return only its diagnostic')
        answer = decode(row['stderr'])
        require(type(answer) is dict and set(answer) == {'status', 'diagnostic'} and
                answer['status'] == 'rejected', 'wrong Source refusal envelope')
        diagnostic = answer['diagnostic']
        require(type(diagnostic) is dict and set(diagnostic) in
                ({'code','message','line','column'}, {'code','message','line','column','source'}), 'wrong diagnostic shape')
        same(diagnostic['code'], item['expected']['code'], 'wrong Source refusal code')
        require(type(diagnostic['message']) is str and diagnostic['message'] and
                all(type(diagnostic[key]) is int and diagnostic[key] > 0 for key in ('line','column')),
                'invalid diagnostic message or location')
        if 'source' in diagnostic:
            same(diagnostic['source'],source.name,'wrong diagnostic source')
        if 'location' in item:
            same({key:diagnostic[key] for key in ('line','column')}, item['location'], 'using refusal missed the candidate')
            same(diagnostic.get('source'), source.name, 'using refusal has wrong source')
    return answer


def expected_actors(items, out, python, lake):
    actors = [('lake-version', [lake, '--version'])]
    for item in items:
        prefix = item['id']
        query = [str(CORE / '.lake/build/bin/declarations'), '--snapshot', str(ROOT / item['provider'])]
        actors.append((prefix + '-before', query))
        actors.append((prefix + '-source', [python, str(ROOT / 'surface/vive'), 'check',
            str(out / ('source-' + prefix + '.vive')), '--core-library', str(ROOT / item['provider']),
            '--core-query', 'compiled', '--lake', lake]))
        actors.append((prefix + '-after', query))
    return actors


def validate_report(report, items, closures):
    """Validate receipts against separately loaded frozen items and Git-bound closures."""
    require(report.get('status') in ('validated', 'passed-pattern-provider-checks'), 'incomplete focused report')
    for key in ('source_revision', 'core_tools_built_from'):
        require(type(report.get(key)) is str and re.fullmatch('[0-9a-f]{40}', report[key]), 'invalid Git pin')
    same(report['freeze_revision'], SOURCE_FREEZE, 'wrong original freeze')
    same(report['setup_revision'], SETUP_FREEZE, 'wrong setup freeze')
    same(report['contracts'], items, 'wrong retained frozen sources')
    same(report['closures'], closures, 'wrong retained Git source closures')
    texts = {path:text for group in closures.values() for path,text in group.items()}
    git_prefix = [(['rev-parse','HEAD'],report['source_revision']+'\n'),
                  (['diff',report['core_tools_built_from'],report['source_revision'],'--','core'],'')]
    frozen_paths = [(SOURCE_FREEZE,PACKET+'cases.json'),(SOURCE_FREEZE,PACKET+'rejections.json'),
                    (SETUP_FREEZE,PACKET+'setup-corrections.json')]
    git_prefix += [(['show',pin+':'+path],None) for pin,path in frozen_paths]
    git_prefix += [(['show',SOURCE_FREEZE+':'+path],texts[path]) for path in PROVIDERS]
    git_prefix += [(['show',report['source_revision']+':'+path],text) for path,text in texts.items()]
    out = Path(report['artifacts'])
    actors = expected_actors(items, out, report['python'], report['lake'])
    rows = report['commands']
    require(type(rows) is list and len(rows) == len(actors), 'missing or duplicate actors')
    snapshots = {}
    for row, (label, argv) in zip(rows, actors):
        same(row['label'], label, 'wrong actor sequence')
        same(row['argv'], argv, 'wrong actor argv')
        same(row['cwd'], str(CORE), 'wrong actor working directory')
        require(row.get('outcome') == 'completed' and type(row.get('returncode')) is int and
                type(row.get('stdout')) is str and type(row.get('stderr')) is str, 'incomplete actor receipt')
        if label == 'lake-version':
            require(row['returncode'] == 0 and row['stderr'] == '' and row['stdout'].startswith('Lake version '), 'wrong Lake identity')
            continue
        item = next(item for item in items if label.startswith(item['id'] + '-'))
        if label.endswith('-source'):
            source_answer(row, item, out / ('source-' + item['id'] + '.vive'))
        else:
            require(row['returncode'] == 0 and row['stderr'] == '', 'provider snapshot failed')
            answer = snapshot_answer(row['stdout'], item['provider'], closures[item['id']])
            if label.endswith('-before'):
                snapshots[item['id']] = answer
            else:
                same(answer, snapshots[item['id']], 'provider projection changed during check')
    guards = report['guards']
    expected_labels = ['initial'] + [suffix for label, _ in actors for suffix in (label+'-before',label+'-after')] + ['final']
    same([row['label'] for row in guards], expected_labels, 'incomplete guard sequence')
    git_expected = git_prefix + [command for _ in guards for command in (
        (['rev-parse','HEAD'],report['source_revision']+'\n'),
        (['status','--porcelain','--',*DEPENDENCIES],''))]
    require(type(report.get('git')) is list and len(report['git']) == len(git_expected), 'incomplete Git receipts')
    for row,(args,stdout) in zip(report['git'],git_expected):
        same(row['argv'],['git',*args],'wrong Git receipt sequence')
        require(row.get('outcome') == 'completed' and type(row.get('returncode')) is int and
                row['returncode'] == 0 and row.get('stderr') == '' and type(row.get('stdout')) is str,
                'failed or malformed Git receipt')
        same(row['cwd'],str(ROOT),'wrong Git working directory')
        if stdout is not None:
            same(row['stdout'],stdout,'wrong Git identity/source receipt')
    frozen = {(pin,path):row['stdout'] for (pin,path),row in zip(frozen_paths,report['git'][2:5])}
    same(contracts(lambda pin,path:frozen[pin,path]),items,'raw Git frozen contracts differ')
    require(set(report['provider_files']) == set(PROVIDERS), 'wrong protected fixture set')
    for path,state in report['provider_files'].items():
        require(type(state) is dict and set(state) == {'mode','hex'} and type(state['mode']) is int and
                0 <= state['mode'] <= 0o7777, 'malformed provider file state')
        same(state['hex'],texts[path].encode().hex(),'provider receipt differs from source closure')
    expected_sources = {str(out / ('source-'+item['id']+'.vive')):item['source'].encode().hex() for item in items}
    initial = guards[0]['sources']
    require(type(initial) is dict and all(type(state) is dict and set(state) == {'mode','hex'} and
            type(state['mode']) is int and 0 <= state['mode'] <= 0o7777 for state in initial.values()),
            'malformed materialized Source state')
    same({path:state['hex'] for path,state in initial.items()}, expected_sources, 'wrong materialized Source bytes')
    for guard in guards:
        same(guard['revision'], report['source_revision'], 'HEAD changed')
        same(guard['dirty'], '', 'protected source changed')
        same(guard['providers'], report['provider_files'], 'provider bytes or modes changed')
        same(guard['sources'], initial, 'materialized Source bytes or modes changed')
    same(report['coverage'], dict(source_checks=4, refusals=3, admissions=1,
         checked_snapshots=8, actors=13, guards=28, Reference=0, native=0), 'wrong focused coverage')


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--core-built-from', required=True)
    args = parser.parse_args(argv)
    out = args.artifacts.resolve()
    owned = ROOT / '.local/object-model-research/pattern-bindings'
    require(out.is_relative_to(owned) and out != owned, 'use a fresh owned private directory')
    out.mkdir(parents=True, exist_ok=False)
    report = dict(format='pattern-provider-checks-1', status='running', commands=[], git=[], guards=[],
        source_revision=None, core_tools_built_from=args.core_built_from,
        freeze_revision=SOURCE_FREEZE, setup_revision=SETUP_FREEZE, artifacts=str(out),
        python=sys.executable, lake=str(args.lake.absolute()),
        limits=['Only four provider-dependent Source admission/refusal checks; no Reference or native execution.',
                'Actual Core checked snapshots authenticate these loaded declarations, not provider runtime behavior.',
                'Original scalar replay and its incomplete provider guards remain historical.',
                'Source queries may refresh existing Core declaration tools; no owned Rust/native outputs are created.'])
    env = {**os.environ, 'PATH':str(args.lake.absolute().parent)+os.pathsep+os.environ.get('PATH','')}
    sources, provider_files = {}, {}

    def save():
        temporary = out / 'report.tmp'
        temporary.write_text(json.dumps(report, indent=2)+'\n')
        temporary.replace(out / 'report.json')

    def execute(label, command, *, cwd, table):
        row = dict(label=label, argv=list(map(str,command)), cwd=str(cwd), outcome='attempted')
        report[table].append(row); save()
        started = time.monotonic()
        try:
            result = run_process(command, cwd=cwd, env=env, timeout=180)
        except BaseException as error:
            row.update(outcome=type(error).__name__, stdout=getattr(error,'stdout','') or '',
                       stderr=getattr(error,'stderr','') or '', elapsed_seconds=time.monotonic()-started)
            save(); raise
        row.update(outcome='completed', returncode=result.returncode, stdout=result.stdout,
                   stderr=result.stderr, elapsed_seconds=time.monotonic()-started)
        save()
        return row

    def git(*arguments):
        row = execute('git', ['git',*arguments], cwd=ROOT, table='git')
        require(row['returncode'] == 0 and row['stderr'] == '', 'Git provenance command failed')
        return row['stdout']

    blobs = {}
    def blob(pin, path):
        key = (pin,path)
        if key not in blobs:
            blobs[key] = git('show',pin+':'+path)
        return blobs[key]

    def guard(label):
        row = dict(label=label, revision=git('rev-parse','HEAD').strip(),
                   dirty=git('status','--porcelain','--',*DEPENDENCIES),
                   providers={path:file_state(ROOT/path) for path in PROVIDERS},
                   sources={path:file_state(Path(path)) for path in sources})
        report['guards'].append(row); save()
        same(row['revision'],report['source_revision'],'HEAD changed during focused replay')
        same(row['dirty'],'','guarded source is dirty')
        same(row['providers'],provider_files,'protected provider changed')
        same(row['sources'],sources,'materialized source changed')

    save()
    try:
        require(re.fullmatch('[0-9a-f]{40}',args.core_built_from), 'use a complete actual Core build pin')
        report['source_revision'] = git('rev-parse','HEAD').strip()
        same(git('diff',args.core_built_from,report['source_revision'],'--','core'),'','actual Core build is stale')
        require(args.lake.is_file() and (CORE/'.lake/build/bin/declarations').is_file(), 'fresh Core declarations and pinned Lake required')
        items = contracts(blob)
        for filename, pin in (('cases.json',SOURCE_FREEZE),('rejections.json',SOURCE_FREEZE),('setup-corrections.json',SETUP_FREEZE)):
            same((ROOT/PACKET/filename).read_bytes().hex(),blob(pin,PACKET+filename).encode().hex(),'frozen packet changed')
        for path in PROVIDERS:
            state = file_state(ROOT/path)
            same(state['hex'],blob(SOURCE_FREEZE,path).encode().hex(),'provider differs from original fixture')
            provider_files[path] = state
        def current_source(path):
            text = blob(report['source_revision'],path)
            same((ROOT/path).read_bytes().hex(),text.encode().hex(),'dependency differs from current Git source')
            return text
        closures = {item['id']:closure(item['provider'],current_source) for item in items}
        report.update(contracts=items, closures=closures, provider_files=provider_files)
        for item in items:
            path = out/('source-'+item['id']+'.vive')
            with path.open('x',encoding='utf-8',newline='') as stream:
                stream.write(item['source'])
            sources[str(path)] = file_state(path)
        guard('initial')
        for label, command in expected_actors(items,out,report['python'],report['lake']):
            guard(label+'-before')
            row = execute(label,command,cwd=CORE,table='commands')
            guard(label+'-after')
            if label.endswith('-source'):
                item = next(item for item in items if label == item['id']+'-source')
                source_answer(row,item,out/('source-'+item['id']+'.vive'))
            else:
                require(row['returncode'] == 0 and row['stderr'] == '', 'focused actor failed: '+label)
                if label != 'lake-version':
                    item = next(item for item in items if label in (item['id']+'-before',item['id']+'-after'))
                    snapshot_answer(row['stdout'],item['provider'],closures[item['id']])
        guard('final')
        report.update(status='validated',coverage=dict(source_checks=4,refusals=3,admissions=1,
            checked_snapshots=8,actors=13,guards=28,Reference=0,native=0))
        validate_report(report,items,closures)
        report['status'] = 'passed-pattern-provider-checks'; save()
    except BaseException as error:
        report.update(status='failed',error=type(error).__name__+': '+str(error)); save()
        if isinstance(error,(KeyboardInterrupt,SystemExit)):
            raise
        print(report['error'],file=sys.stderr)
        return 1
    print('PASS: four frozen provider checks and eight checked snapshots; no runtime/native cohort.')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
