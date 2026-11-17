"""Qualify standalone direct owning returns through both explicit call modes.

This receiver has its own Source/Core/Reference/native executions. Reusing the
frozen cases and test marker does not inherit existing-package qualification.
"""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CORE = ROOT/'core'
PRIOR = ROOT/'surface/tests/resources/buffered-writer/uncertainty'
REFERENCE = ROOT/'surface/tests/host-ordering/HostReference.lean'


def require(value, message):
    if not value:
        raise ValueError(message)


def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    loaded = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(loaded)
    return loaded


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--revision', required=True)
    parser.add_argument('--lake', type=Path, required=True)
    parser.add_argument('--cc', default='cc')
    parser.add_argument('--forwarding-aliases', action='store_true',
                        help='qualify uninstrumented private/public provider aliases only')
    args = parser.parse_args()
    require(args.output.is_absolute(), '--output must be an absolute fresh /tmp directory')
    out = args.output.resolve()
    require(out.is_relative_to(Path('/tmp')), 'fixtures and owned outputs belong under /tmp')
    out.mkdir(parents=True, exist_ok=False)
    report = dict(status='preparing', commands=[], reference=[], native=[], grants=[], retired=[])
    owned, code = [], 1

    def save():
        (out/'report.json').write_text(json.dumps(report, indent=2)+'\n')

    def git(*argv):
        return subprocess.check_output(['git', *argv], cwd=ROOT, text=True).strip()

    try:
        require(sys.platform.startswith('linux'), 'Linux file actor required')
        revision = git('rev-parse', 'HEAD')
        require(revision == git('rev-parse', args.revision), 'HEAD differs')
        require(args.lake.is_absolute() and args.lake.is_file(), 'absolute Lake required')
        cc = shutil.which(args.cc)
        require(cc, 'system C compiler required')
        sources = module('standalone_owning_return_sources', HERE/'sources.py')
        helpers = module('standalone_owning_return_marker', HERE/'package-runtime.py')
        model = module('standalone_owning_return_stimuli', PRIOR/'model.py')
        observer = module('standalone_owning_return_observer', PRIOR/'check.py')
        tools = {name:CORE/'.lake/build/bin'/name
                 for name in ('vive','nativeC','declarations','surfaceCompiler')}
        tools.update(lake=args.lake, lean=args.lake.parent/'lean', cc=Path(cc))
        guarded = [ROOT/'surface/vive', Path(__file__).resolve(), HERE/'sources.py',
            HERE/'package-runtime.py', sources.RECIPE, sources.contracts.BASE, REFERENCE,
            CORE/'lean-toolchain', PRIOR/'model.py', PRIOR/'check.py', PRIOR/'provider.vive',
            PRIOR/'writer_actor.c', PRIOR/'writer_actor.h', PRIOR/'host.c',
            *list((CORE/'runtime').rglob('*.h'))]
        stats = {str(path):(path.stat().st_size,path.stat().st_mtime_ns)
                 for path in [*tools.values(),*guarded]}
        env = dict(os.environ, PATH=os.environ.get('PATH','')+os.pathsep+str(args.lake.parent))
        cases = json.loads((PRIOR/'CASES.json').read_text())['rows']
        wires = json.loads((PRIOR/'WIRE.json').read_text())['rows']
        controls = json.loads((PRIOR/'CLEANUP-CONTROLS.json').read_text())['rows']
        require((len(cases),len(wires),len(controls)) == (6,6,3), 'cohort changed')
        require([row['id'] for row in cases] == [row['id'] for row in wires], 'wire IDs differ')
        for name,pin,_count in sources.COHORTS:
            path = PRIOR/name
            require(path.read_bytes() == subprocess.check_output(['git','show',
                pin+':'+str(path.relative_to(ROOT))],cwd=ROOT), 'frozen cohort changed: '+name)

        def register(path):
            info = path.stat()
            stats[str(path)] = (info.st_size,info.st_mtime_ns)

        def guard():
            require(git('rev-parse','HEAD') == revision, 'HEAD changed')
            for path,identity in stats.items():
                info = Path(path).stat()
                require((info.st_size,info.st_mtime_ns) == identity, 'tool/input changed: '+path)

        def run(label, argv, expected=0):
            guard()
            command = list(map(str,argv))
            try:
                result = subprocess.run(command,cwd=CORE,env=env,capture_output=True,
                                        text=True,timeout=600)
                record = dict(label=label,argv=command,expected=expected,exit=result.returncode,
                              stdout=result.stdout,stderr=result.stderr)
            except subprocess.TimeoutExpired as error:
                def decoded(value):
                    return value.decode(errors='replace') if isinstance(value,bytes) else value or ''
                record = dict(label=label,argv=command,expected=expected,exit=None,status='timeout',
                              stdout=decoded(error.stdout),stderr=decoded(error.stderr))
                report['commands'].append(record)
                report['child_timeout'] = True
                save()
                raise
            report['commands'].append(record)
            save()
            require(result.returncode == expected,label+': unexpected exit '+str(result.returncode))
            guard()
            return result.stdout

        inputs,support = out/'inputs',out/'support'
        inputs.mkdir()
        support.mkdir()
        combined = support/'combined.h'
        combined.write_text('/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */\n'+
            '#include '+json.dumps(str(PRIOR/'writer_actor.h'))+'\n'+
            'bool bw_helper_enter(uint64_t *data);\nuint64_t bw_helper_entry_calls(void);\n')
        marker,host = support/'marker.c',support/'host.c'
        marker.write_text(helpers.MARKER_C)
        host.write_text(sources.contracts.replace_once((PRIOR/'host.c').read_text(),
            'bw_actor_report(); puts("}");',
            'bw_actor_report(); printf(",\\"helper_entry_calls\\":%" PRIu64 "}\\n",bw_helper_entry_calls());'))
        direct_kinds = (('private-alias','public-alias') if args.forwarding_aliases
                        else ('private-direct','public-direct'))
        kinds = direct_kinds if args.forwarding_aliases else sources.ACCEPTED
        clients = {}
        for kind in kinds:
            directory = inputs/kind
            directory.mkdir()
            if args.forwarding_aliases:
                original = sources.client_source(kind.replace('-alias','-direct'))
                public = 'pub ' if kind == 'public-alias' else ''
                client = sources.contracts.replace_once(original, public+sources.DIRECT,
                    public+'relay = w.flush_outcome();\n')
                require('mark_entry' not in client, 'alias client must be uninstrumented')
            else:
                client = helpers.instrument(sources,kind)
            clients[kind] = str(sources.materialize(directory,client=client))
        native_provider = inputs/'native-provider.vive'
        native_provider.write_text((PRIOR/'provider.vive').read_text()+helpers.NATIVE_MARKER)
        steps = []
        for kind in kinds:
            indexes = range(6) if kind in direct_kinds else (0,)
            for index in indexes:
                row = cases[index]
                steps.append(dict(id=kind+'-'+row['id'],kind=kind,cohort='reused-original',
                    scenario=index,actions=row['actions'],inputs=list(map(int,row['inputs'])),
                    expected=dict(ok=True,words=wires[index]['words'],elements_held=0),
                    original_case=index,helper_entry_calls=0 if args.forwarding_aliases else 1))
            if kind in direct_kinds:
                for index in (1,2):
                    row = controls[index]
                    steps.append(dict(id=kind+'-'+row['id'],kind=kind,cohort='reused-cleanup',
                        scenario=index+6,actions=cases[2 if index == 2 else 0]['actions'],
                        inputs=list(map(int,row['inputs'])),expected=dict(ok=False,words=[],elements_held=0),
                        core_refusal=index == 1,invalid_payload=index == 2,cleanup=row['expected'],
                        helper_entry_calls=0 if args.forwarding_aliases else 1))
            else:
                steps.append(dict(id=kind+'-guard1',kind=kind,cohort='entry-timing',scenario=6,
                    actions=cases[0]['actions'],inputs=[17,33,0,1],
                    expected=dict(ok=False,words=[],elements_held=0),cleanup=controls[0]['expected'],
                    helper_entry_calls=1 if kind == 'scalar-extra' else 0))
        require(len(steps) == (16 if args.forwarding_aliases else 20),'bounded matrix changed')
        expected_counts = dict(reference=len(steps)*2,native=len(steps)*4,grants=2)
        expected_commands = 186 if args.forwarding_aliases else 246
        for step in steps:
            provider = inputs/(step['id']+'-provider.vive')
            provider.write_text(model.source(step['actions'],core_refusal=step.get('core_refusal',False),
                invalid_payload=step.get('invalid_payload',False))+helpers.REFERENCE_MARKER)
            tape = inputs/(step['id']+'-tape.json')
            tape.write_text(json.dumps([dict(id=step['id'],procedure='surface_export',
                inputs=[dict(kind='word',value=value) for value in step['inputs']])])+'\n')
            step.update(provider=str(provider),tape=str(tape))
        profiles = []
        for opt in ('0','2'):
            directory = out/('O'+opt)
            directory.mkdir()
            actor_object,marker_object = directory/'actor.o',directory/'marker.o'
            owned.extend([('object',actor_object),('object',marker_object)])
            common = [cc,'-std=c11','-D_POSIX_C_SOURCE=200809L','-O'+opt,'-I',PRIOR]
            profiles.append(dict(opt=opt,actor=str(actor_object),marker=str(marker_object),
                actor_cc=list(map(str,[*common,'-c',PRIOR/'writer_actor.c','-o',actor_object])),
                marker_cc=list(map(str,[*common,'-c',marker,'-o',marker_object]))))
        modes = []
        for mode in ('inline','shared'):
            directory = out/mode
            directory.mkdir()
            entries = []
            for kind in kinds:
                work = directory/kind
                work.mkdir()
                core,c = work/'native.vive',work/'native.c'
                entry = dict(kind=kind,core=str(core),c=str(c),
                    emit=list(map(str,[ROOT/'surface/vive','emit-core-export',clients[kind],
                        '--entry','run','--calls',mode,'--core-library',native_provider,
                        '--core-query','compiled','--lake',args.lake,'--output',core])),
                    check=list(map(str,[tools['vive'],'check',core])),
                    render=list(map(str,[tools['nativeC'],'export',core,'surface_export','vive_writer_run',
                        '--trust-foreign-module',native_provider])),native=[])
                if kind == direct_kinds[0]:
                    entry['missing_grant'] = dict(argv=entry['render'][:-2],expected_exit=1,
                        diagnostic='requires host trust for declaring module')
                for profile in profiles:
                    binary = work/('native-O'+profile['opt'])
                    owned.append(('executable',binary))
                    link = [cc,'-std=c11','-D_POSIX_C_SOURCE=200809L','-O'+profile['opt'],
                        '-I',CORE/'runtime','-I',PRIOR,'-include',combined,c,
                        profile['actor'],profile['marker'],host,'-o',binary]
                    entry['native'].append(dict(opt=profile['opt'],cc=list(map(str,link)),
                        runs=[dict(id=step['id'],argv=list(map(str,[binary,step['scenario'],*step['inputs']])))
                              for step in steps if step['kind'] == kind]))
                entries.append(entry)
            reference = []
            for step in steps:
                core = directory/(step['id']+'-reference.vive')
                reference.append(dict(id=step['id'],core=str(core),
                    emit=list(map(str,[ROOT/'surface/vive','emit-core-export',clients[step['kind']],
                        '--entry','run','--calls',mode,'--core-library',step['provider'],
                        '--core-query','compiled','--lake',args.lake,'--output',core])),
                    check=list(map(str,[tools['vive'],'check',core])),
                    run=list(map(str,[args.lake,'env','lean','--run',REFERENCE,core,step['tape']]))))
            modes.append(dict(mode=mode,reference=reference,variants=entries))
        plan = dict(revision=revision,steps=steps,modes=modes,profiles=profiles,
            expected_counts=expected_counts,
            original_cases=cases,wire=wires,cleanup_controls=controls,
            eligibility='Existing stored Core WriteState nominal only; no split-exit Queued/Retry or constructor representation synthesis.',
            scope='Actual standalone Source/Core/Reference and nativeO0/O2 observations through inline/shared; existing-package evidence is separate.',
            topology='Actor and retained entry-marker objects compile once per optimization profile; each standalone scalar-root executable links each object once.',
            caveats=[
                'The corrected private mark_entry has Result[DoneValue,DoneValue] Source type. Native invokes the existing trusted nounwind test-only host counter; Reference uses a pure stub with no counter claim.',
                'Entry counter0/1 distinguishes caller-argument/helper-body guard1 traps. Equal cleanup counts alone do not establish entry timing.',
                'Code64 releases selected Uncertain once without old Dirty cleanup; consumed refusal has only provider discard. False scalar publication preserves987654321.',
                'Original six/two cleanup histories are informed reuse, not new independent cohorts. CloseErr7 remains in its separate packet.',
                'Every C renderer receives the exact explicit foreign-module grant. One missing-grant control per call mode must independently refuse.',
                'Prebuilt frontend/Core tools and selected input/tool stat guards do not establish full SDK closure or tool build provenance. No compiler build, package CLI, native owning ABI, native theorem or performance claim.',
            ],input_hashes={str(path.relative_to(out)):sha256(path)
                for path in [*inputs.rglob('*'),*support.iterdir()] if path.is_file()})
        if args.forwarding_aliases:
            plan.update(gate='forwarding-aliases',expected_commands=expected_commands,
                scope='Actual uninstrumented private/public forwarding aliases through standalone Source/Core/Reference and nativeO0/O2, inline/shared; no direct-helper entry timing claim.',
                topology='Actor and unused entry-marker objects compile once per optimization profile; each alias scalar-root executable links each object once.',
                alias_recipe='Replace only the complete final direct relay definition with relay = w.flush_outcome();, retaining pub for the public alias.',
                caveats=[
                    'Alias clients have no mark_entry declaration or invocation. The retained native counter must stay0; this is an unused-marker check, not alias entry-timing evidence. Reference makes no counter observation.',
                    *plan['caveats'][2:],
                ])
        (out/'plan.json').write_text(json.dumps(plan,indent=2)+'\n')
        for path in [*inputs.rglob('*'),*support.iterdir()]:
            if path.is_file():
                register(path)
        report.update(status='running',revision=revision,scope=plan['scope'],topology=plan['topology'],
            caveats=plan['caveats'],tools={name:dict(path=str(path),
                size=stats[str(path)][0],mtime_ns=stats[str(path)][1]) for name,path in tools.items()})
        if args.forwarding_aliases:
            report.update(gate=plan['gate'],expected_counts=expected_counts,
                          expected_commands=expected_commands)
        save()
        # All Source/provider inputs, literal outcomes and commands precede the
        # first actual frontend/Core/Reference/native command.
        for profile in profiles:
            run('O'+profile['opt']+'-actor-cc',profile['actor_cc'])
            register(Path(profile['actor']))
            run('O'+profile['opt']+'-marker-cc',profile['marker_cc'])
            register(Path(profile['marker']))
        by_id = {step['id']:step for step in steps}
        for mode in modes:
            name = mode['mode']
            for row in mode['reference']:
                label = name+'-'+row['id']
                run(label+'-emit',row['emit'])
                register(Path(row['core']))
                run(label+'-Core',row['check'])
                observed = json.loads(run(label+'-Reference',row['run']))
                step = by_id[row['id']]
                report['reference'].append(dict(mode=name,id=step['id'],cohort=step['cohort'],
                    expected=step['expected'],observed=observed))
                save()
                require(len(observed) == 1 and observed[0]['id'] == step['id'], 'Reference row identity differs')
                require({key:observed[0][key] for key in ('ok','words','elements_held')} == step['expected'],
                        label+': Reference result differs')
            for variant in mode['variants']:
                label = name+'-'+variant['kind']
                run(label+'-native-emit',variant['emit'])
                register(Path(variant['core']))
                run(label+'-native-Core',variant['check'])
                if 'missing_grant' in variant:
                    refused = variant['missing_grant']
                    run(name+'-missing-grant',refused['argv'],expected=refused['expected_exit'])
                    require(refused['diagnostic'] in report['commands'][-1]['stderr'],
                            'missing-grant refusal was unrelated')
                    report['grants'].append(dict(mode=name,exit=1,module=str(native_provider)))
                Path(variant['c']).write_text(run(label+'-nativeC',variant['render']))
                register(Path(variant['c']))
                for profile in variant['native']:
                    run(label+'-cc-O'+profile['opt'],profile['cc'])
                    for invocation in profile['runs']:
                        step = by_id[invocation['id']]
                        observed = json.loads(run(name+'-O'+profile['opt']+'-'+step['id'],invocation['argv']))
                        report['native'].append(dict(mode=name,opt=profile['opt'],id=step['id'],
                            cohort=step['cohort'],observed=observed,
                            expected_entry_calls=step['helper_entry_calls']))
                        save()
                        require(observed['helper_entry_calls'] == step['helper_entry_calls'],
                                step['id']+': observable helper entry count differs')
                        if 'original_case' in step:
                            index = step['original_case']
                            observer.compare_native(observed,cases[index],wires[index])
                        else:
                            helpers.compare_cleanup(observed,step['cleanup'])
        require(all(len(report[key]) == count for key,count in expected_counts.items()),
                'incomplete standalone matrix')
        require(len(report['commands']) == expected_commands, 'standalone command count differs')
        guard()
        report.update(status='passed',counts=expected_counts,
            command_exits={str(value):sum(row['exit'] == value for row in report['commands'])
                for value in {row['exit'] for row in report['commands']}})
        code = 0
    except Exception as error:
        report.update(status='failed',failure=str(error))
    finally:
        if report.get('child_timeout'):
            report['retained_after_timeout'] = [str(path) for _,path in owned if path.exists()]
        else:
            for kind,path in owned:
                if path.is_file():
                    info = path.stat()
                    report['retired'].append(dict(kind=kind,path=str(path),bytes=info.st_size,
                        allocated=info.st_blocks*512,sha256=sha256(path)))
                    path.unlink()
        save()
        (out/'actual.exit').write_text(str(code)+'\n')
    print(json.dumps({key:report.get(key) for key in ('status','failure','counts')}))
    return code


if __name__ == '__main__':
    raise SystemExit(main())
