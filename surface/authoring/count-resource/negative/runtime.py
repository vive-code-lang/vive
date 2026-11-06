#!/usr/bin/env python3
"""Qualify six frozen informed wrong policies, without token accounting.

Intended public path: surface/authoring/count-resource/negative/runtime.py.
Uses the actual positive qualifier's ABI validator and guarded receiver. A
standalone run is explicitly separate from a passed complete 56-row baseline.
"""
import argparse
from copy import deepcopy
import importlib.util
import json
import os
from pathlib import Path
import resource
import stat
import sys

sys.dont_write_bytecode = True
if len(sys.argv) > 1 and sys.argv[1] == '--_exec':
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    os.execv(sys.argv[2], sys.argv[2:])

ROOT = next(parent for parent in Path(__file__).resolve().parents
            if (parent/'AGENTS.md').is_file() and
            (parent/'surface/tests/resources/count-iteration/runtime.py').is_file())
OLD = 'surface/tests/resources/count-iteration/'
HERE = 'surface/authoring/count-resource/'
NEG = HERE+'negative/'
POSITIVE = HERE+'runtime.py'
BASE = '7a9aa1b858579e54110695b1252e3bf868365551'
MANUAL = '0f01694437f9d7fc911b1e63668ede235fd0d37d'
BOUNDARY = '4ae304636052fab711414f4c5d3c43a6e1f46b68'
NEGATIVE = '2e1612225e37856cf3be95051556a7a3e5f1dfe6'
FIRST_STATIC = 'bd58a0b157e494219f2908d8eb313edf516a491e'
CORE = 'a603557438004418a81ffba1eeaae8262180434d'
PROVIDER = OLD+'preserved/provider.vive'
PROFILE = 'cost-close-payload-v1'
EDITORIAL = ['core/spec/SPEC.html', 'core/spec/SPEC.md']
POLICIES = ('add-before-break','stride-two','swap-both-causes',
            'read-zero-is-success','hoist-small-before-zero','omit-selected-done-guard')
FAILED = 'failed-informed-owner-count-wrong-policy'
PASSED = 'passed-informed-owner-count-six-wrong-policies'
STANDALONE = 'passed-standalone-six-wrong-policies-baseline-unqualified'
DYNAMIC_SETUP_FIELDS = frozenset(('status','commands','git_commands','guards','files',
    'projections','cleanup','failures','first_failure','remaining_outputs','validated_stages',
    'recovered_bytes','recovered_allocated_bytes','observations','ABI_rejections',
    'retirement_inspection_retries'))
TRANSCRIPT_FIELDS = ('commands','git_commands','guards','files','projections','cleanup',
    'validated_stages','observations','ABI_rejections','recovered_bytes',
    'recovered_allocated_bytes','retirement_inspection_retries')


def require(value, message):
    if not value:
        raise ValueError(message)


def load(path, name):
    require(path.resolve() == path and not path.is_symlink(), 'redirected helper origin')
    spec = importlib.util.spec_from_file_location(name, path)
    require(spec is not None and spec.loader is not None, 'missing helper loader')
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    require(Path(module.__file__).resolve() == path, 'loaded helper origin changed')
    return module


def setup_snapshot(data, normalize):
    return normalize({key:value for key,value in data.items() if key not in DYNAMIC_SETUP_FIELDS})


def transcript_snapshot(data, normalize):
    return {key:normalize(data[key]) for key in TRANSCRIPT_FIELDS}


def verify_transcripts(data, persisted, trusted, normalize, same):
    for key,expected in trusted.items():
        same(normalize(data[key]),expected,'checked live transcript changed: '+key)
        same(persisted[key],expected,'persisted transcript changed: '+key)


def receiver_class(positive):
    rt = positive.rt

    class Receiver(positive.Qualifier):
        def __init__(self, args, helpers, tools):
            self.external_texts = {}
            super().__init__(args, helpers, tools)
            self.negative = self.out/'tree'/NEG
            self.provider = self.out/'tree'/PROVIDER
            self.manual = self.out/'tree'/HERE/'control.vive'
            self.observer = self.out/'tree'/HERE/'observer.c'
            self.rows, self.units, self.scripts, self.plan = [], [], {}, []
            self.validated, self.declared, self.expected_files = [], [], {}
            self.data.update(format='owner-count-wrong-policy-runtime-1',
                status='running-informed-wrong-policies', first_failure=None,
                baseline_scope='pending-prerequisite', counts_executed=False,
                Source_emissions=0, coverage={}, ABI_rejections=[], observations=[],
                validated_stages=[], mutation_controls='six-informed-wrong-policies',
                limits='Six informed wrong-policy histories and prior custody refusals; '
                    'not new original acceptance, broad resource support, native refinement, '
                    'tokens, timing, deployment size or whole-agent efficiency.')
            self.save()

        def guard(self, phase):
            super().guard(phase)
            for path, text in self.external_texts.items():
                rt.same(path.read_text(), text, 'external prerequisite changed')

        def fail(self, error, stage):
            item = dict(stage=stage, type=type(error).__name__, message=self.norm(error))
            if self.data['first_failure'] is None:
                self.data['first_failure'] = deepcopy(item)
            self.data['failures'].append(item)
            self.data['status'] = FAILED
            self.save()

        def receipt(self, path, name):
            path = path.absolute()
            info = path.lstat()
            require(path.resolve() == path and path.is_relative_to(ROOT/'.local') and
                stat.S_ISREG(info.st_mode) and info.st_uid == os.getuid() and
                stat.S_IMODE(info.st_mode) in (0o600,0o644), 'unsafe prerequisite receipt')
            text = path.read_text()
            self.external_texts[path] = text
            self.baseline_files[path] = [info.st_dev,info.st_ino,info.st_size,
                info.st_mtime_ns,stat.S_IMODE(info.st_mode)]
            self.keep(self.out/'prerequisites'/name, text, role='frozen-external-prerequisite')
            return rt.decode(text)

        def input(self, revision, path):
            existing=[x for x in self.data.get('source_inputs',[])
                      if x['path']==path and x['revision']==revision]
            if existing:
                require(len(existing)==1,'duplicate frozen input binding')
                text=self.git('show',revision+':'+path)
                rt.same(text,existing[0]['text'],'repeated frozen input changed')
                rt.same(self.regular(ROOT/path),text,'current repeated input changed')
                return text
            return super().input(revision,path)

        def static_prerequisite(self):
            prior = self.receipt(self.args.first_static_report, 'first-static-failure.json')
            rt.same((prior['format'],prior['status'],prior['source_revision'],len(prior['commands'])),
                ('owner-count-negative-admission-1','failed-negative-admission-controls',
                 FIRST_STATIC,7), 'wrong preserved first static failure')
            require(prior['failures'] and prior['commands'][-1]['returncode'] == 1,
                    'first parse failure was erased')
            data = self.receipt(self.args.static_report, 'static-passed.json')
            rt.same((data['format'],data['status'],data['source_revision'],data['failures']),
                ('owner-count-negative-admission-1',
                 'passed-negative-admission-controls-policy-behavior-unrun',NEGATIVE,[]),
                'static negative prerequisite has not passed')
            rt.same(data['actual_Core_tools_built_from'], CORE, 'static Core provenance changed')
            require(data['behavior_executed'] is False and data['native_executed'] is False and
                    data['counts_executed'] is False, 'static receipt claims another scope')
            listing = self.git('ls-tree','-r','--name-only',NEGATIVE,'--',NEG).splitlines()
            paths = [p for p in listing if Path(p).suffix in ('.py','.json','.vive','.md')]
            rt.same(sorted(data['inputs']), sorted(paths), 'static full input inventory changed')
            for path in paths:
                text = self.input(NEGATIVE,path)
                rt.same(data['inputs'][path],text,'static receipt input not frozen')
            commands = data['commands']
            labels = [*POLICIES,*(x['id'] for x in self.refusals),
                      'ABI-counterfeit-admit','ABI-counterfeit-snapshot']
            rt.same([x['label'] for x in commands],labels,'static14 command coverage/order')
            for command, case in zip(commands[:6],self.policies):
                rt.same(command['argv'],[str(ROOT/'core/.lake/build/bin/vive'),'check',
                    str(ROOT/case['path'])],'static policy argv changed')
                require(command['outcome']=='completed' and command['returncode']==0 and
                        not command['stderr'],'static policy not admitted')
            for command, case in zip(commands[6:12],self.refusals):
                rt.same(command['argv'],[str(ROOT/'core/.lake/build/bin/vive'),'check',
                    str(ROOT/case['path'])],'static refusal argv changed')
                require(command['outcome']=='completed' and command['returncode']==1 and
                    not command['stdout'] and case['expected_diagnostic_fragment'] in command['stderr'],
                    'static refusal was an unrelated parse/slot failure')
            for command in commands[12:]:
                require(command['outcome']=='completed' and command['returncode']==0 and
                        not command['stderr'],'static ABI counterfeit not admitted')
            rt.same(commands[12]['argv'],[str(ROOT/'core/.lake/build/bin/vive'),'check',
                str(ROOT/self.abi['path'])],'static ABI admission argv changed')
            rt.same(commands[13]['argv'],[str(ROOT/'core/.lake/build/bin/declarations'),'--snapshot',
                str(ROOT/self.abi['path'])],'static ABI snapshot argv changed')
            rt.same(data['admitted_policies'],list(POLICIES),'static admitted policies changed')
            rt.same([x['id'] for x in data['refusals']],[x['id'] for x in self.refusals],
                    'static custody refusal coverage changed')
            require(len(data['ABI_rejections'])==2,'static ABI negative missing an entry')
            self.data['static_prerequisite'] = dict(revision=NEGATIVE,commands=14,
                policies=6,specific_refusals=6,ABI_entries=2,first_failure_preserved=True,
                limits='Prior14 actor receipt; actual positive ABI validator is separately exercised below.')

        def baseline_prerequisite(self):
            if self.args.standalone:
                self.data['baseline_scope']='standalone-baseline-unqualified'
                self.data['baseline_prerequisite']=None
                return
            data = self.receipt(self.args.baseline_report,'complete56-baseline.json')
            require(data['format']=='count-resource-cost-runtime-1' and data['status']==positive.PASSED
                and data['first_failure'] is None and data['failures']==[] and
                data['remaining_outputs']==[], 'complete56 baseline has not passed')
            rt.same(data['coverage'],positive.COVERAGE,'baseline complete coverage changed')
            rt.same(data['core_tools_built_from'],CORE,'baseline actual Core pin differs')
            rt.same(data['adapter_profile'],PROFILE,'baseline adapter profile differs')
            rt.same(data['validated_stages'],[x['label'] for x in data['planned_actors']],
                    'baseline has unvalidated stages')
            require(len(data['commands'])==positive.COVERAGE['commands'] and
                    len(data['cleanup'])==18, 'incomplete baseline actor/cleanup inventory')
            for command in data['commands']:
                require(command['outcome']=='completed' and type(command['returncode']) is int,
                        'incomplete baseline actor')
                wanted=1 if command['kind']=='grant-denial' else 0
                require(command['returncode']==wanted,'baseline actor failed')
            for item in data['cleanup']:
                require(item['removed'] is True and item['absent'] is True and item['consumers']==[],
                        'baseline cleanup is incomplete')
            bindings={x['path']:x['blob'] for x in data['source_inputs']}
            baseline_inputs=(HERE+'control.vive',HERE+'boundaries/cases.json',PROVIDER,
                OLD+'legacy/observations.json',POSITIVE,OLD+'runtime.py',
                *rt.HELPER_PATHS.values(),'surface/tests/results/Reference.lean',
                HERE+'adapters.py',HERE+'observer.c',OLD+'observer.c')
            for path in baseline_inputs:
                require(path in bindings,'baseline did not bind a shared semantic input')
                rt.same(bindings[path],self.git('rev-parse',self.args.source_revision+':'+path).strip(),
                        'baseline shared input changed')
            for path in ('surface/compiler','surface/tools','surface/vive'):
                rt.same(data['source_objects'][path],
                    self.git('rev-parse',self.args.source_revision+':'+path).strip(),
                    'baseline Surface implementation changed')
            self.data['baseline_scope']='complete56-baseline-passed-separate-receipt'
            self.data['baseline_prerequisite']=dict(source_revision=data['source_revision'],
                status=data['status'],coverage=deepcopy(data['coverage']),
                limits='Intake of a separately passed complete receipt; no baseline target rerun here.')

        def setup(self):
            for actual,wanted in ((self.args.core_tools_built_from,CORE),
                                  (self.args.manual_revision,MANUAL),
                                  (self.args.boundary_revision,BOUNDARY),
                                  (self.args.negative_revision,NEGATIVE)):
                rt.same(actual,wanted,'changed selected immutable source pin')
            rt.same(self.git('diff','--name-only',CORE,self.args.source_revision,'--','core').splitlines(),
                    EDITORIAL,'Core differs beyond reviewed editorial specs')
            own=Path(__file__).resolve().relative_to(ROOT).as_posix()
            paths=[own,POSITIVE,OLD+'runtime.py',*rt.HELPER_PATHS.values(),
                   'surface/tests/results/Reference.lean',HERE+'adapters.py']
            require(len(paths)==len(set(paths)),'duplicate executable helper inventory')
            for path in paths:
                self.input(self.args.source_revision,path)
            self.data['helper_inventory']=paths
            self.data['helper_objects']={path:next(x['blob'] for x in self.data['source_inputs']
                if x['path']==path and x['revision']==self.args.source_revision) for path in paths}
            self.data['source_objects']={path:self.git('rev-parse',self.args.source_revision+':'+path).strip()
                for path in (*[p for p in rt.DEPENDENCIES if p not in rt.INITIALIZERS],HERE.rstrip('/'))}
            self.adapt=positive.load(ROOT/HERE/'adapters.py','_wrong_policy_cost_adapter')
            provider=self.input(BASE,PROVIDER)
            control=self.input(MANUAL,HERE+'control.vive')
            old=self.input(BASE,OLD+'legacy/observations.json')
            bounds=self.input(BOUNDARY,HERE+'boundaries/cases.json')
            self.policies=rt.decode(self.input(NEGATIVE,NEG+'policy.json'))['cases']
            self.refusals=rt.decode(self.input(NEGATIVE,NEG+'refusals.json'))['cases']
            self.abi=rt.decode(self.input(NEGATIVE,NEG+'abi.json'))
            rt.same([x['id'] for x in self.policies],list(POLICIES),'six policy inventory changed')
            require(len(self.refusals)==6,'custody refusal inventory changed')
            self.keep(self.provider,provider,role='unchanged-provider')
            self.keep(self.manual,control,role='unchanged-positive-manual')
            self.keep(self.out/'fixtures/original20.json',old,role='unchanged-original20')
            self.keep(self.out/'fixtures/boundaries36.json',bounds,role='unchanged-informed36')
            for path in (HERE+'observer.c',OLD+'observer.c'):
                self.keep(self.out/'tree'/path,self.input(self.args.source_revision,path),role='physical-observer')
            originals={'legacy':{x['id']:x for x in rt.decode(old)['cases']},
                       'boundaries':{x['id']:x for x in rt.decode(bounds)['cases']}}
            for policy in self.policies:
                require(control.count(policy['before'])==1,'mutation anchor is not unique')
                changed=control.replace(policy['before'],policy['after'])
                relocation=policy['import_relocation']
                require(changed.count(relocation['before'])==1,'wrong mutation import anchor')
                changed=changed.replace(relocation['before'],relocation['after'])
                rt.same(changed,self.input(NEGATIVE,policy['path']),'physical mutation differs from frozen edit')
                path=self.out/'tree'/policy['path']
                self.keep(path,changed,role='exact-frozen-wrong-policy',policy=policy['id'])
                rt.same(rt.imported_paths(policy['path'],changed),[PROVIDER],'wrong policy provider closure')
                row=deepcopy(originals[policy['literal_packet']][policy['original_row']])
                rt.same((row['entry'],row['inputs']),(policy['entry'],policy['inputs']),'selected original row changed')
                correct_ref=dict(inputs=row['inputs'],**row['expected_public'])
                correct_native=(self.h['contract'].native_expected(row) if policy['literal_packet']=='legacy'
                                else row['expected_native'])
                wrong_ref=policy['expected_Reference_wrong']; wrong_native=policy['expected_native_wrong']
                rt.same(wrong_ref['inputs'],row['inputs'],'wrong literal used different inputs')
                require(positive.canonical(wrong_ref)!=positive.canonical(correct_ref) and
                    positive.canonical(wrong_native)!=positive.canonical(correct_native),
                    'wrong-policy literal does not distinguish the original')
                rt.same((wrong_native['ok'],wrong_native['words']),
                        (wrong_ref['ok'],wrong_ref['words']),'wrong backend public literals disagree')
                key=positive.canonical(row['provider'])
                if key not in self.scripts:
                    name='provider-'+str(len(self.scripts)).zfill(2)
                    scripted=self.adapt.transform_provider(provider,row['provider'])
                    changes=positive.raw_leaf_projection(provider,scripted,self.h['reference'])
                    script=self.out/'scripted'/name/'provider.vive'
                    self.keep(script,scripted,role='scripted-raw-leaf-provider',provider=name)
                    self.scripts[key]=dict(id=name,path=script,controls=row['provider'],changes=changes)
                directory=self.out/'units'/policy['id']
                self.units.append(dict(id=policy['id'],core=path,entry=policy['entry'],
                    directory=directory,projection=self.out/'reference'/policy['id']/'client.vive',
                    script=self.scripts[key],row=row,wrong_ref=wrong_ref,wrong_native=wrong_native,
                    correct_ref=correct_ref,correct_native=correct_native))
            require(len(self.scripts)==4,'changed six-policy provider grouping')
            self.data['raw_leaf_projections']=self.normalize([dict(id=x['id'],path=str(x['path']),
                original=str(self.provider),controls=x['controls'],changes=x['changes'])
                for x in self.scripts.values()])
            self.abi_path=self.out/'tree'/self.abi['path']
            self.keep(self.abi_path,self.input(NEGATIVE,self.abi['path']),role='admitted-ABI-counterfeit-no-export')
            self.static_prerequisite()
            self.adapter_prerequisite()
            self.tool_baseline()
            self.baseline_prerequisite()
            self.plan=plan(self)
            self.data['planned_actors']=self.normalize(self.plan)
            self.data['coverage']=dict(commands=len(self.plan),policies=6,Reference=6,native=18,
                builds=18,retirements=18,provider_scripts=4,Reference_projections=6,
                ABI_counterfeit_entries=2,prior_specific_custody_refusals=6,Source_emissions=0)
            self.initial_files=deepcopy(self.expected_files)
            self.setup_metadata=setup_snapshot(self.data,self.normalize)
            self.save()

    return Receiver


def plan(r):
    specs=[]; core=ROOT/'core/.lake/build/bin'
    def add(label,kind,argv,**facts):
        specs.append(dict(label=label,kind=kind,argv=list(map(str,argv)),**facts))
    def snapshot(label,path,subject,**facts):
        add(label+'-check','admit',[core/'vive','check',path],path=str(path),subject=subject,**facts)
        add(label+'-snapshot','snapshot',[core/'declarations','--snapshot',path],path=str(path),subject=subject,**facts)
    add('lean-version','lean-version',[r.tools['lake'],'env','lean','--version'],cwd=str(ROOT/'core'))
    add('cc-version','cc-version',[r.tools['cc'],'--version'])
    snapshot('positive-manual',r.manual,'positive')
    snapshot('ABI-counterfeit',r.abi_path,'ABI-counterfeit')
    snapshot('provider-before',r.provider,'provider')
    for script in r.scripts.values():
        snapshot(script['id'],script['path'],'script')
    for unit in r.units:
        ident=unit['id']; path=unit['core']
        snapshot(ident,path,'policy',unit=ident)
        snapshot(ident+'-projection',unit['projection'],'projection',unit=ident,project=True)
        add(ident+'-Reference','Reference',[r.tools['lake'],'env','lean','--run',
            ROOT/'surface/tests/results/Reference.lean',unit['projection'],unit['entry'],
            ','.join(map(str,unit['row']['inputs']))],cwd=str(ROOT/'core'),unit=ident)
        export=[core/'nativeC','export',path,unit['entry'],'vive_loop']
        add(ident+'-missing-grant','grant-denial',export,unit=ident)
        add(ident+'-wrong-grant','grant-denial',[*export,'--trust-foreign-module',path],unit=ident)
        add(ident+'-export','export',[*export,'--trust-foreign-module',r.provider],unit=ident)
        for mode,flags in r_positive_modes(r).items():
            binary=unit['directory']/(mode+'.bin')
            add(ident+'-'+mode+'-build','build',[r.tools['cc'],'-std=c11',*flags,
                '-DVIVE_OBSERVER_REPORT','-I',ROOT/'core/runtime',unit['directory']/'generated.c',
                r.observer,'-o',binary],unit=ident,binary=str(binary))
            add(ident+'-'+mode+'-native','native',[binary,*map(str,r.h['contract'].native_arguments(unit['row']))],
                unit=ident,binary=str(binary))
    snapshot('provider-after',r.provider,'provider-after')
    require(len(specs)==102 and len({s['label'] for s in specs})==102,'wrong exact actor inventory')
    return specs


def r_positive_modes(r):
    # The actual positive module is bound and loaded once, not duplicated here.
    return r.positive_module.MODES


def execute(r):
    positive=r.positive_module; rt=positive.rt
    provider_interface=None; interfaces={}; abi_checked=False
    for spec in r.plan:
        r.current_stage=spec['label']
        unit=next((u for u in r.units if u['id']==spec.get('unit')),None)
        if spec.get('project') and spec['kind']=='admit':
            text,changes=rt.project_imports(r.regular(unit['core']),str(unit['core']),
                str(unit['projection']),str(r.provider),str(unit['script']['path']))
            require(len(changes)==1,'unexpected import-only projection closure')
            r.keep(unit['projection'],text,role='reversible-import-only-policy',policy=unit['id'])
            r.keep(unit['projection'].with_name('inputs.json'),positive.canonical(
                dict(row_id=unit['row']['id'],inputs=unit['row']['inputs']))+'\n',role='input-only-tape',policy=unit['id'])
            r.data['projections'].append(r.normalize(dict(original=str(unit['core']),
                path=str(unit['projection']),provider=str(r.provider),replacement=str(unit['script']['path']),
                changes=changes,source_emission=False,policy=unit['id'])))
        if spec['kind'] in ('grant-denial','export','build','native'):
            require(abi_checked and len(r.data['ABI_rejections'])==2,
                    'actual positive ABI validator has not rejected the admitted counterfeit')
        if spec['kind']=='build':
            Path(spec['binary']).parent.mkdir(mode=0o700,parents=True,exist_ok=True)
        text=r.run(spec); kind=spec['kind']
        if kind=='snapshot':
            value=r.normalize(rt.decode(text)); path=r.norm(spec['path'])
            rt.same((value['version'],value['entry']),(1,path),'checked snapshot identity changed')
            rt.same(value['sources'],rt.checked_sources(path,r.data['files']),
                    'snapshot does not bind retained complete closure')
            subject=spec['subject']; interface=value['interface']
            if subject=='positive':
                for entry in ('run','early'):
                    positive.check_manual_abi(interface,entry)
            elif subject=='ABI-counterfeit':
                for entry in ('run','early'):
                    try:
                        positive.check_manual_abi(interface,entry)
                    except ValueError as error:
                        require('manual masks/types changed' in str(error),
                                'ABI counterfeit rejected for an unrelated contract')
                        r.data['ABI_rejections'].append(dict(entry=entry,validator=POSITIVE+':check_manual_abi',
                            diagnostic=str(error),admitted=True,exported=False))
                    else:
                        raise ValueError('actual positive ABI validator accepted the counterfeit')
                abi_checked=True
            elif subject=='provider':
                provider_interface=interface
            elif subject in ('provider-after','script'):
                rt.same(interface,provider_interface,'raw-leaf projection changed provider interface')
            elif subject=='policy':
                for entry in ('run','early'):
                    positive.check_manual_abi(interface,entry)
                interfaces[unit['id']]=interface
            elif subject=='projection':
                positive.check_manual_abi(interface,unit['entry'])
                rt.same(interface,interfaces[unit['id']],'import-only projection changed policy ABI')
        elif kind=='Reference':
            actual=rt.decode(text)
            rt.same(actual,unit['wrong_ref'],'Reference did not produce exact frozen wrong behavior')
            require(positive.canonical(actual)!=positive.canonical(unit['correct_ref']),
                    'Reference wrong policy passed original literal')
            r.data['observations'].append(r.normalize(dict(backend='Reference',policy=unit['id'],
                original_row=unit['row']['id'],actual=actual,original=unit['correct_ref'],original_rejected=True)))
        elif kind=='export':
            rt.check_c_abi(text,dict(rows=[unit['row']],outputs=3))
            r.keep(unit['directory']/'generated.c',text,role='actual-nativeC-policy-export',policy=unit['id'])
        elif kind=='build':
            rt.same(text,'','C compiler wrote unexpected stdout')
            require(Path(spec['binary']) in r.binary_facts,'successful C build has no owned output identity')
        elif kind=='native':
            actual=rt.decode(text)
            rt.same(actual,unit['wrong_native'],'native did not produce exact frozen wrong JSON')
            require(positive.canonical(actual)!=positive.canonical(unit['correct_native']),
                    'native wrong policy passed original literal')
            r.data['observations'].append(r.normalize(dict(backend='native',policy=unit['id'],
                mode=Path(spec['binary']).stem,original_row=unit['row']['id'],actual=actual,
                original=unit['correct_native'],original_rejected=True)))
            r.retire(Path(spec['binary']),spec['label'])
        elif kind=='admit':
            require(text.startswith('checked '),'actual Core admission missing')
        elif kind=='lean-version':
            require('Lean' in text and 'version' in text,'missing actual Lean identity')
        elif kind=='cc-version':
            require('clang' in text.lower() or 'gcc' in text.lower(),'missing actual C compiler identity')
        r.validated.append(spec['label']); r.data['validated_stages'].append(spec['label']); r.save()


def seal(r, trusted_transcripts):
    rt=r.positive_module.rt
    persisted=rt.decode((r.out/'report.json').read_text())
    verify_transcripts(r.data,persisted,trusted_transcripts,r.normalize,rt.same)
    rt.same(r.data['validated_stages'],[s['label'] for s in r.plan],'missing validated stage')
    require(len(r.data['commands'])==102 and len(r.data['observations'])==24 and
        len(r.data['ABI_rejections'])==2 and len(r.data['projections'])==6 and
        len(r.data['cleanup'])==18 and not r.data['remaining_outputs'] and
        r.data['failures']==[] and r.data['first_failure'] is None,'incomplete counterfeit gate')
    rt.same(r.normalize(r.plan),r.data['planned_actors'],'predeclared command plan changed')
    for spec,command,declared in zip(r.plan,r.data['commands'],r.declared):
        require(command['outcome']=='completed','unfinished process actor')
        for key,value in declared.items():
            rt.same(command[key],value,'prelaunch actor identity changed')
        rt.same(command['label'],spec['label'],'actor order changed')
    for item in r.data['cleanup']:
        require(item['removed'] is True and item['absent'] is True and item['consumers']==[] and
                item['bytes']>0,'incomplete output retirement')
    expected=deepcopy(r.initial_files)
    for unit in r.units:
        expected[r.norm(unit['projection'])]=dict(role='reversible-import-only-policy',policy=unit['id'])
        expected[r.norm(unit['projection'].with_name('inputs.json'))]=dict(role='input-only-tape',policy=unit['id'])
        expected[r.norm(unit['directory']/'generated.c')]=dict(role='actual-nativeC-policy-export',policy=unit['id'])
    rt.same(r.expected_files,expected,'unexpected artifact role/path')
    rt.same(sorted(x['path'] for x in r.data['files']),sorted(expected),'retained file inventory changed')
    physical=set()
    for path in r.out.rglob('*'):
        info=path.lstat()
        require(path.resolve()==path and not path.is_symlink(),'redirected owned artifact')
        if stat.S_ISDIR(info.st_mode):
            continue
        require(stat.S_ISREG(info.st_mode),'nonregular owned artifact')
        physical.add(r.norm(path))
    rt.same(sorted(physical),sorted([*expected,r.norm(r.out/'report.json')]),
            'unexpected/missing physical artifact')
    for item in r.data['files']:
        rt.same(r.norm(r.regular(r.physical(item['path']))),item['text'],'artifact bytes changed')
    for key,value in r.setup_metadata.items():
        rt.same(r.normalize(r.data[key]),value,'pre-actor setup metadata changed')


def main(argv=None):
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('artifacts','source-revision','manual-revision','boundary-revision','negative-revision',
                 'adapter-revision','adapter-report','primary-report','static-report','first-static-report',
                 'core-tools-built-from','lake'):
        parser.add_argument('--'+name,required=True,
            type=Path if name in ('artifacts','adapter-report','primary-report','static-report','first-static-report') else str)
    baseline=parser.add_mutually_exclusive_group(required=True)
    baseline.add_argument('--baseline-report',type=Path)
    baseline.add_argument('--standalone',action='store_true')
    parser.add_argument('--cc',default='clang')
    args=parser.parse_args(argv)
    positive=load(ROOT/POSITIVE,'_owner_count_actual_positive_qualifier')
    rt=positive.rt
    for name in ('source_revision','manual_revision','boundary_revision','negative_revision',
                 'adapter_revision','core_tools_built_from'):
        rt.immutable(getattr(args,name))
    tools=dict(python=rt.executable(sys.executable),lake=rt.executable(args.lake),cc=rt.executable(args.cc))
    r=receiver_class(positive)(args,rt.helpers(),tools)
    r.positive_module=positive
    error=None
    try:
        require(r.data['environment']['VIVE_LOOP_PROFILE'] is None,'unset VIVE_LOOP_PROFILE')
        r.guard('initial')
        rt.same(r.git('check-ignore',r.data['artifacts_relative']).strip(),
                r.data['artifacts_relative'],'artifact path is not ignored')
        r.setup(); execute(r)
    except BaseException as exc:
        error=exc; r.fail(exc,getattr(r,'current_stage','setup'))
    finally:
        for binary in r.owned:
            if binary.exists() or binary.is_symlink():
                try:
                    r.retire(binary,'failure-finalization')
                except BaseException as exc:
                    if error is None:
                        error=exc
                    r.fail(exc,'cleanup')
        r.data['remaining_outputs']=[r.norm(p) for p in r.owned if p.exists() or p.is_symlink()]
        r.data['recovered_bytes']=sum(x['bytes'] for x in r.data['cleanup'])
        r.data['recovered_allocated_bytes']=sum(x['allocated_bytes'] for x in r.data['cleanup'])
        try:
            r.guard('final')
        except BaseException as exc:
            if error is None:
                error=exc
            r.fail(exc,'final-guard')
        r.save()
    if error is not None:
        raise error
    try:
        trusted_transcripts=transcript_snapshot(r.data,r.normalize)
        seal(r,trusted_transcripts)
    except BaseException as exc:
        r.fail(exc,'seal'); raise
    r.data['status']=STANDALONE if args.standalone else PASSED
    r.save()
    print(json.dumps(dict(status=r.data['status'],coverage=r.data['coverage'],
        recovered_allocated_bytes=r.data['recovered_allocated_bytes'])))
    return 0


if __name__=='__main__':
    raise SystemExit(main())
