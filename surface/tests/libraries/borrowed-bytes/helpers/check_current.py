#!/usr/bin/env python3
"""Qualify frozen helper-window admission; this receiver never enables it."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
CORE = ROOT/'core'
FREEZE = '77a1a8cae'
ADDITIONS_FREEZE = 'ff302f42d'


def require(condition, message):
    if not condition: raise RuntimeError(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--core-tools-built-from', required=True)
    parser.add_argument('--phase', choices=('baseline', 'candidate'), default='baseline')
    args = parser.parse_args()
    out, lake = args.artifacts.resolve(), args.lake.resolve()
    out.mkdir(parents=True, exist_ok=False)

    def git(*argv):
        return subprocess.check_output(['git', *argv], cwd=ROOT, text=True).strip()

    revision = git('rev-parse', 'HEAD')
    build = git('rev-parse', args.core_tools_built_from)
    guarded = ['core', 'surface/compiler', 'surface/tools', str(HERE.relative_to(ROOT))]
    report = dict(status='running', phase=args.phase, source_revision=revision,
                  core_tools_built_from=build, freeze_commit=FREEZE, runtime_execution=False,
                  commands=[], cases=[], raw_controls=[], nominal_controls=[], provider_admissions=0, emitted_core_admissions=0,
                  limits='Source check/emission and Core admission only;no Reference/native or edit/host qualification.')

    def norm(value):
        return str(value).replace(str(out), '$RUN_ROOT').replace(str(ROOT), '$VIVE_ROOT')

    def save():
        temp = out/'report.tmp'
        temp.write_text(json.dumps(report, indent=2)+'\n'); temp.replace(out/'report.json')

    def unchanged():
        require(git('rev-parse', 'HEAD') == revision, 'HEAD changed during receiver')
        require(not git('status', '--porcelain', '--', *guarded), 'guarded source is dirty')

    def run(label, argv, expected=0):
        result = subprocess.run(list(map(str, argv)), cwd=ROOT, text=True, capture_output=True, timeout=120)
        report['commands'].append(dict(label=label, argv=list(map(norm, argv)), returncode=result.returncode,
                                       stdout=norm(result.stdout), stderr=norm(result.stderr)))
        save()
        require(result.returncode == expected, label+': '+str(result.returncode)+' '+result.stderr[-2000:])
        return result

    save()
    try:
        unchanged()
        require(not git('diff', build, revision, '--', 'core'), 'Core differs from tool build')
        for name in ('cases.json', 'ordering.json', 'provider.vive', 'additions.json'):
            path = HERE/name
            freeze = ADDITIONS_FREEZE if name == 'additions.json' else FREEZE
            frozen = subprocess.check_output(['git', 'show', freeze+':'+path.relative_to(ROOT).as_posix()], cwd=ROOT)
            require(frozen == path.read_bytes(), 'changed frozen input: '+name)
        values = json.loads((HERE/'cases.json').read_text())
        ordering = json.loads((HERE/'ordering.json').read_text())
        additions = json.loads((HERE/'additions.json').read_text())
        report['additional_freeze'] = ADDITIONS_FREEZE
        providers = [('values', HERE/'provider.vive')]
        for kind in ('native', 'reference'):
            path = out/(kind+'-provider.vive'); path.write_text(ordering[kind+'_provider'])
            providers.append((kind, path))
        for name, provider in providers:
            run(name+'-provider-admission', [CORE/'.lake/build/bin/vive', 'check', provider])
            report['provider_admissions'] += 1
        interfaces = {name: json.loads(run(name+'-interface',
            [CORE/'.lake/build/bin/declarations', provider]).stdout) for name, provider in providers}
        sys.path.insert(0, str(ROOT))
        from surface.compiler.core_calls import CoreLibrary
        from surface.compiler.frontend import Checked, Diagnostic
        from surface.compiler.profiles import SourceProfile
        campaigns = [('values', values['cases'], providers[0][1]),
                     ('ordering-native', ordering['cases'], providers[1][1]),
                     ('ordering-reference', ordering['cases'], providers[2][1])]
        campaigns += [('additional-values', [c for c in additions['cases'] if c['provider']=='values'], providers[0][1]),
                      ('additional-native', [c for c in additions['cases'] if c['provider']=='ordering'], providers[1][1]),
                      ('additional-reference', [c for c in additions['cases'] if c['provider']=='ordering'], providers[2][1])]
        for group, cases, provider in campaigns:
            provider_name = next(name for name, path in providers if path == provider)
            raw_library = CoreLibrary(provider, interfaces[provider_name], out,
                experimental_word_outcomes=True, experimental_byte_views=True)
            for case in cases:
                label = group+'-'+case['id']
                source = out/(label+'.surface.vive'); source.write_text(case['source'])
                expected = case[args.phase]
                admitted = expected['status'] == 'checked'
                common = ['--core-library', provider, '--lake', lake, '--core-query', 'compiled']
                command = [sys.executable, ROOT/'surface/vive', 'check', source, *common]
                result = run(label+'-check', command, 0 if admitted else 2)
                if not admitted:
                    diagnostic = json.loads(result.stderr)['diagnostic']
                    require(diagnostic['code'] == expected['code'], label+': unexpected diagnostic '+str(diagnostic))
                for strategy in ('inline', 'shared'):
                    path, mapping = out/(label+'-'+strategy+'.vive'), out/(label+'-'+strategy+'.map.json')
                    emit = [sys.executable, ROOT/'surface/vive', 'emit-core-export', source, *common,
                            '--entry', 'run', '--calls', strategy, '--output', path, '--map', mapping]
                    result = run(label+'-'+strategy, emit, 0 if admitted else 2)
                    if admitted:
                        require(path.is_file() and mapping.is_file(), 'missing emitted product')
                        run(label+'-'+strategy+'-core', [CORE/'.lake/build/bin/vive', 'check', path])
                        report['emitted_core_admissions'] += 1
                    else:
                        require(not path.exists() and not mapping.exists() and not result.stdout,
                                'refused emission published products')
                report['cases'].append(dict(group=group, id=case['id'], admitted=admitted,
                                             code=None if admitted else expected['code']))
                if case['id'] == 'whole-root-control':
                    control = Checked(case['source'], raw_library, source_profile=SourceProfile.CONTROL)
                    report['raw_controls'].append(dict(group=group, id=case['id'], admitted=True,
                                                       profile=control.api('run')['profile']))
                else:
                    try:
                        Checked(case['source'], raw_library, source_profile=SourceProfile.CONTROL)
                    except Diagnostic as error:
                        require(error.code == 'S_VIEW', 'raw control changed its refusal: '+str(error))
                        report['raw_controls'].append(dict(group=group, id=case['id'], admitted=False, code=error.code))
                    else: raise RuntimeError('raw control unexpectedly admitted a helper window')
                unchanged(); save()
        identity = additions['preservation']['declared_Bytes']
        for normal in (False, True):
            library = CoreLibrary.for_source(providers[0][1], interfaces['values'], out) if normal else None
            value = Checked(identity['source'], library, source_profile=SourceProfile.READONLY_BYTES if normal else SourceProfile.CONTROL)
            require(value.api('run')['profile'] == identity['api_profile'], 'nominal Bytes changed identity')
            report['nominal_controls'].append(dict(normal=normal, profile=value.api('run')['profile']))
        report['status'] = 'passed'; unchanged(); save()
        print('PASS:', len(report['cases']), 'Source/provider cases;', report['emitted_core_admissions'],
              'emitted Core admissions;no runtime execution')
    except Exception as error:
        report.update(status='failed', error=str(error)); save()
        print('FAIL:', error, file=sys.stderr); return 1
    return 0


if __name__ == '__main__': raise SystemExit(main())
