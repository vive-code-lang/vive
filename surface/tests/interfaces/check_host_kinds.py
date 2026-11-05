"""Replay frozen host-kind facts through both actual checked query engines."""
import argparse
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
CORE = ROOT/'core'
CONTRACT = Path(__file__).with_name('host-kinds.json')
sys.path.insert(0, str(ROOT))
from surface.tests.cross_layer.processes import run_process


def require(value, message):
    if not value:
        raise RuntimeError(message)


def same(left, right, message):
    require(json.dumps(left, sort_keys=True)==json.dumps(right, sort_keys=True), message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--baseline', type=Path)
    parser.add_argument('--artifacts', type=Path, required=True)
    args = parser.parse_args()
    lake, out = args.lake.resolve(), args.artifacts.resolve()
    out.mkdir(parents=True, exist_ok=False)
    contract = json.loads(CONTRACT.read_text())
    def git(*argv):
        return subprocess.check_output(['git', *argv], cwd=ROOT, text=True).strip()
    revision = git('rev-parse', 'HEAD')
    report = dict(status='running', source_revision=revision,
                  core_tools_built_from=git('rev-parse', args.core_tools_built_from),
                  phase='candidate' if args.baseline else 'baseline', commands=[], queries=[],
                  source_admission=False, runtime_execution=False)
    def norm(text):
        return str(text).replace(str(out), '$RUN_ROOT').replace(str(ROOT), '$VIVE_ROOT')
    def save():
        tmp = out/'report.tmp'; tmp.write_text(norm(json.dumps(report, indent=2))+'\n'); tmp.replace(out/'report.json')
    def run(label, argv, expected=0, decode=True):
        try:
            p = run_process(argv, cwd=CORE, timeout=180)
        except BaseException as error:
            report['commands'].append(dict(label=label, argv=list(map(norm, argv)), outcome=type(error).__name__,
                stdout=norm(getattr(error, 'stdout', '') or ''), stderr=norm(getattr(error, 'stderr', '') or '')))
            save(); raise
        report['commands'].append(dict(label=label, argv=list(map(norm, argv)), returncode=p.returncode,
                                       stdout=norm(p.stdout), stderr=norm(p.stderr))); save()
        require(p.returncode==expected, label+': '+p.stderr)
        if expected:
            require(not p.stdout and 'expected an import' in p.stderr, 'changed private-host refusal')
            return dict(returncode=p.returncode, diagnostic=norm(p.stderr))
        require(not p.stderr, label+': '+p.stderr)
        return json.loads(p.stdout) if decode else p.stdout
    def unchanged():
        require(git('rev-parse', 'HEAD')==revision, 'HEAD changed during query gate')
        require(not git('status', '--porcelain', '--', 'core', str(CONTRACT.relative_to(ROOT)),
                        str(Path(__file__).relative_to(ROOT)), 'surface/tests/cross_layer/processes.py'),
                'guarded query source changed')
    save()
    try:
        unchanged()
        require(not git('diff', report['core_tools_built_from'], revision, '--', 'core'), 'Core differs from actual tool build')
        run('refresh-query-dependencies', [lake, 'build', 'declarations', 'Vive.Core.Declarations'], decode=False)
        report['query_dependency_refresh_revision'] = revision
        baseline = json.loads(args.baseline.read_text()) if args.baseline else None
        if baseline:
            require(baseline['status']=='passed-baseline-host-kind-omission', 'missing complete baseline')
            require(len(baseline['queries'])==14, 'incomplete baseline queries')
        for fixture, relative in contract['fixtures'].items():
            source = ROOT/relative
            for mode, flags in (('public', []), ('within', ['--within']), ('snapshot', ['--snapshot'])):
                for engine in ('compiled', 'interpreted'):
                    label = fixture+'-'+mode+'-'+engine
                    command = ([CORE/'.lake/build/bin/declarations'] if engine=='compiled' else
                               [lake, 'env', 'lean', '--run', 'tools/declarations.lean', '--'])
                    raw = run(label, [*command, *flags, source])
                    interface = raw['interface'] if mode=='snapshot' else raw
                    same([row['name'] for row in interface['nominals']], contract['nominal_order'], 'changed nominal order')
                    for row in interface['nominals']:
                        name = row['name']
                        local = fixture=='definitions' and mode=='within' and name in contract['defining_module_fields']
                        fields = contract['defining_module_fields'][name] if local else contract['public_fields'][name]
                        same(row['fields'], fields, 'changed field visibility: '+label+'/'+name)
                        constructible = True if local else contract['public_constructible'][name]
                        same(row['constructible'], constructible, 'changed construction visibility')
                        same(row['resource'], name in contract['resource_names'], 'changed resource kind')
                        same(row['hostOwned'], name in contract['host_owned_names'], 'changed host-owned kind')
                        if args.baseline and name in contract['host_views']:
                            require(row.get('hostView') is True, 'missing exact checked host marker')
                        else:
                            require('hostView' not in row, 'unexpected host marker')
                    if mode=='snapshot':
                        require(type(raw['version']) is int and raw['version']==1 and Path(raw['entry']).resolve()==source,
                                'wrong checked snapshot root/version')
                        paths = [source]+([] if fixture=='definitions' else [ROOT/contract['fixtures']['definitions']])
                        same(raw['sources'], [[str(path), path.read_text()] for path in paths], 'wrong source snapshot closure')
                    if baseline:
                        old = next(row for row in baseline['queries'] if row['label']==label)
                        stripped = deepcopy(raw)
                        for row in (stripped['interface'] if mode=='snapshot' else stripped)['nominals']:
                            row.pop('hostView', None)
                        same(norm(json.dumps(stripped, sort_keys=True)), json.dumps(old['actual'], sort_keys=True),
                             'query changed beyond positive host classification')
                    report['queries'].append(dict(label=label, actual=raw)); save()
            for mode in ('public', 'within', 'snapshot'):
                rows = [q['actual'] for q in report['queries'] if q['label'].startswith(fixture+'-'+mode+'-')]
                same(*rows, 'compiled/interpreted metadata differs')
            unchanged()
        for engine in ('compiled', 'interpreted'):
            label = 'private-host-'+engine
            command = ([CORE/'.lake/build/bin/declarations'] if engine=='compiled' else
                       [lake, 'env', 'lean', '--run', 'tools/declarations.lean', '--'])
            raw = run(label, [*command, ROOT/contract['private_host_refusal']], expected=65)
            if baseline:
                same(raw, next(row['actual'] for row in baseline['queries'] if row['label']==label),
                     'private-host admission changed')
            report['queries'].append(dict(label=label, actual=raw)); save()
        report['status'] = 'passed-candidate-host-kind-classification' if baseline else 'passed-baseline-host-kind-omission'
        unchanged(); save()
        print('PASS:', report['status'], '12 checked queries and two private-host refusals; no Source/runtime execution')
    except BaseException as error:
        report.update(status='failed', error=type(error).__name__+': '+str(error)); save(); raise


if __name__=='__main__':
    main()
