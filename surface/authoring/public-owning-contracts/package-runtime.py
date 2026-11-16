"""Finite external-package Source/Core/Reference and same-API cache controls."""
import argparse
from copy import deepcopy
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PRIOR = ROOT/'surface/tests/resources/buffered-writer/uncertainty'
PACKET = ROOT/'surface/tests/modules/public-owning-contracts'


def require(value, message):
    if not value:
        raise ValueError(message)


def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    loaded = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(loaded)
    return loaded


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--revision', required=True)
    parser.add_argument('--package-core', type=Path, default=ROOT/'core/.lake/build/bin/packageCore')
    args = parser.parse_args()
    require(args.output.is_absolute(), '--output must be an absolute fresh directory')
    out = args.output.resolve()
    require(out.is_relative_to(Path('/tmp')), 'fixtures and package cache belong under /tmp')
    out.mkdir(parents=True, exist_ok=False)
    report = dict(status='running', commands=[], histories=[], cleanup=[], holdouts=[], mutations=[])
    code = 1

    def save():
        (out/'report.json').write_text(json.dumps(report, indent=2)+'\n')

    def git(*argv):
        return subprocess.check_output(['git', *argv], cwd=ROOT, text=True).strip()

    try:
        revision = git('rev-parse', 'HEAD')
        require(revision == git('rev-parse', args.revision), 'HEAD differs')
        require(args.package_core.is_absolute() and args.package_core.is_file(), 'prebuilt absolute packageCore required')
        info = args.package_core.stat()
        tool_stat = (info.st_size, info.st_mtime_ns)
        env = dict(os.environ, VIVE_PACKAGE_CORE=str(args.package_core))
        model = module('package_writer_stimuli', PRIOR/'model.py')
        authority = module('package_writer_factory', PACKET/'authority.py')
        cases = json.loads((PRIOR/'CASES.json').read_text())['rows']
        wires = json.loads((PRIOR/'WIRE.json').read_text())['rows']
        controls = json.loads((PRIOR/'CLEANUP-CONTROLS.json').read_text())['rows']
        require(len(cases) == 6 and len(controls) == 3, 'cohort changed')
        for name, pin in (('CASES.json','ad72cdb1a'), ('WIRE.json','ad72cdb1a'),
                          ('CLEANUP-CONTROLS.json','58f0c8d1d')):
            path = PRIOR/name
            require(path.read_bytes() == subprocess.check_output(['git','show',
                pin+':'+str(path.relative_to(ROOT))], cwd=ROOT), 'frozen cohort changed: '+name)

        def guard():
            require(git('rev-parse','HEAD') == revision, 'HEAD changed')
            require((args.package_core.stat().st_size,args.package_core.stat().st_mtime_ns) == tool_stat,
                    'package compiler changed')

        def run(label, argv):
            guard()
            command = list(map(str, argv))
            result = subprocess.run(command, cwd=ROOT, env=env,
                capture_output=True, text=True, timeout=600)
            report['commands'].append(dict(label=label, argv=command, expected=0,
                exit=result.returncode, stdout=result.stdout, stderr=result.stderr))
            save()
            require(result.returncode == 0, label+': unexpected exit '+str(result.returncode))
            guard()
            return json.loads(result.stdout)

        scaffold = out/'scaffold'
        # The existing recipe's default mode only writes fixtures and plan.json;
        # it issues no package command, build or native operation.
        run('prepare-existing-package-recipe', [sys.executable, HERE/'package-probe.py',
            '--output', scaffold, '--revision', revision, '--package-core', args.package_core])
        external, raw = scaffold/'external-client', scaffold/'raw'
        cache, provider = scaffold/'cache', raw/'provider.vive'
        inputs = out/'inputs'
        inputs.mkdir()
        argv = [ROOT/'vive', 'package', 'run', external, '--cache', cache,
                '--entry', 'client.run', '--inputs']

        def package_command(action, path):
            return [ROOT/'vive','package',action,path,'--cache',cache]

        steps = []
        for i, row in enumerate(cases+controls):
            actions = row['actions'] if i < 6 else cases[2 if i == 8 else 0]['actions']
            body = model.source(actions, core_refusal=i == 7, invalid_payload=i == 8)+authority.FACTORY
            path = inputs/(row['id']+'-provider.vive')
            path.write_text(body)
            steps.append(dict(id=row['id'], cohort='histories' if i < 6 else 'cleanup',
                provider=str(path), inputs=list(map(int,row['inputs'])),
                expected=dict(status='ok',result=wires[i]['words'][0]) if i < 6 else dict(status='err',result=None)))
        actions = deepcopy(cases[0]['actions'])
        actions['close'] = {'err':7}
        close7 = model.source(actions)+authority.FACTORY
        path = inputs/'close-err7-provider.vive'
        path.write_text(close7)
        steps.append(dict(id='close-err7', cohort='holdouts', provider=str(path),
                          inputs=[17,33,0,0], expected=dict(status='ok',result=2125824)))
        before_body, after_body = '  set data 7\n  return err\nend', '  set data 8\n  return err\nend'
        require(close7.count(before_body) == 1, 'one executable close mutation point required')
        close8 = close7.replace(before_body,after_body,1)
        require(close8.count(after_body) == 1, 'one second executable close mutation point required')
        close64 = close8.replace(after_body,'  set data 64\n  return err\nend',1)
        mutation_steps = []
        for identity, text, expected in (
            ('same-api-close-err8',close8,dict(status='ok',result=2129920)),
            ('same-api-close-err64',close64,dict(status='err',result=None)),
        ):
            path = inputs/(identity+'-provider.vive')
            path.write_text(text)
            mutation_steps.append(dict(id=identity,provider=str(path),inputs=[17,33,0,0],expected=expected))
        plan = dict(revision=revision, scope='External package client; real package Source/Core admission and scripted Reference scores only.',
            cache=str(cache), steps=steps, mutations=mutation_steps,
            package_run_prefix=list(map(str,argv)),
            cache_commands=dict(external_check=list(map(str,package_command('check',external))),
                raw_interface=list(map(str,package_command('interface',raw))),
                external_interface=list(map(str,package_command('interface',external)))),
            caveats=[
                'Original six histories are informed reused scores, not native file/event telemetry.',
                'Three cleanup controls remain separate. Selected NoReceipt Code64 must actually refuse; owner-carrier header ranges alone do not establish that guard.',
                'CloseErr7 and later same-API close body mutations are scripted controls; no native/C builds or elements_held observation.',
                'Every package command must exit0; ordinary program refusal is exactly status err/result null. Unknown failures are retained and stop the receiver.',
                'Same-API means unchanged raw mandatory contracts and logical external module API, not unchanged body or optional optimization summaries.',
            ])
        # All literal expectations and provider inputs precede the first actual
        # package query. Changing provider paths per case would miss this cache
        # obligation; all runs intentionally replace one private /tmp path.
        (out/'plan.json').write_text(json.dumps(plan,indent=2)+'\n')
        report.update(revision=revision, scope=plan['scope'], caveats=plan['caveats'],
            provider_inputs={step['id']:hashlib.sha256(Path(step['provider']).read_bytes()).hexdigest()
                             for step in steps+mutation_steps},
            build='Prebuilt packageCore with HEAD and tool size/mtime guards; no full build provenance.')
        for step in steps:
            provider.write_bytes(Path(step['provider']).read_bytes())
            observed = run(step['id'], [*argv,*step['inputs']])
            report[step['cohort']].append(dict(id=step['id'],expected=step['expected'],observed=observed))
            save()
            require(observed == step['expected'], step['id']+': Reference result differs')

        raw_before = run('raw-interface-before-body-mutation',package_command('interface',raw))
        logical_before = run('external-interface-before-body-mutation',package_command('interface',external))
        for step in mutation_steps:
            previous = hashlib.sha256(provider.read_bytes()).hexdigest()
            provider.write_bytes(Path(step['provider']).read_bytes())
            require(hashlib.sha256(provider.read_bytes()).hexdigest() != previous, 'provider body did not change')
            checked = run(step['id']+'-cache-check',package_command('check',external))
            require('writer_raw@1' in checked['admitted_packages'] and 'close_clean' in checked['checked'], 'changed raw-package close body was not rechecked')
            current_raw = run(step['id']+'-raw-interface',package_command('interface',raw))
            current_logical = run(step['id']+'-external-interface',package_command('interface',external))
            require(current_raw['contracts'] == raw_before['contracts'], 'raw mandatory API changed')
            require(current_logical['modules'] == logical_before['modules'], 'logical Source API changed')
            observed = run(step['id'], [*argv,*step['inputs']])
            report['mutations'].append(dict(id=step['id'],api_equal=True,body_rechecked=True,
                expected=step['expected'],observed=observed,checked=checked['checked']))
            save()
            require(observed == step['expected'], step['id']+': stale or incorrect Reference result')
        require(tuple(len(report[key]) for key in ('histories','cleanup','holdouts','mutations')) ==
                (6,3,1,2), 'incomplete package matrix')
        report.update(status='passed',counts={key:len(report[key])
            for key in ('histories','cleanup','holdouts','mutations')})
        code = 0
    except Exception as error:
        report.update(status='failed',failure=str(error))
    save()
    (out/'actual.exit').write_text(str(code)+'\n')
    print(json.dumps({key:report.get(key) for key in ('status','failure','counts')}))
    return code


if __name__ == '__main__':
    raise SystemExit(main())
