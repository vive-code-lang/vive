#!/usr/bin/env python3
"""Optimized Source product correspondence; no fresh Reference/native execution.

After Root commits/reviews this file and the independently authored audit.py:
  python -O -B optimized.py --source-revision FULL --audit-revision FULL \
    --normal-root ABS_NORMAL02 --first-attempt ABS_NORMAL01 \
    --normal-report-blob ROOT_SELECTED_SHA1 --lake ABS --build-report ABS \
    --reader-report ABS --transport-report ABS --artifacts FRESH_IGNORED_ABS

The 157 targets are 59 optimized Source actors, 72 Core checks/snapshots and
26 actual C exports. The original 102 Reference/204 native observations remain
historical and are reused only by complete Core/map/snapshot/C correspondence.
Any mismatch stops; there is no normalization or automatic runtime fallback.
"""
import argparse
from copy import deepcopy
import hashlib
import importlib.util
import json
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys


ROOT = next(p for p in Path(__file__).resolve().parents if (p/'surface/AGENTS.md').is_file())
HERE = 'surface/tests/pattern-scope-composition/'
NORMAL = '7c1d1be3e7996fb9ebea55b6db1873443bb6e89f'
MODE_FIX = 'c30c3bf1cb5a95a59b6a22934b93d516daea1dff'
APPROVED_REPLAY = 'd5801e3a7feaca95b6f39e216d476ce6f16170ea'
REVIEW = 'd5801e3a7feaca95b6f39e216d476ce6f16170ea'
REVIEW_BLOB = '498e9b1dabf106160c66681662f30f1be030364e'
CORE_TREE = 'f98cf8aa54e78a6624b172588fe17af15c31c8b1'
REPLAY = HERE+'replay.py'
AUDIT = HERE+'audit.py'


def need(value, message):
    if not value:
        raise ValueError(message)


def git(*args):
    result = subprocess.run(['git',*args],cwd=ROOT,capture_output=True,timeout=60)
    need(result.returncode == 0 and not result.stderr,'immutable Git read failed')
    return result.stdout


def load(relative, revision, name):
    """Exact committed source, direct compile, no cached module/bytecode fallback."""
    path = ROOT/relative
    raw = git('show',revision+':'+relative)
    need(path.resolve() == path and path.read_bytes() == raw and name not in sys.modules,
         'unapproved/reused helper: '+relative)
    module = importlib.util.module_from_spec(importlib.util.spec_from_file_location(name,path))
    sys.modules[name] = module
    exec(compile(raw,str(path),'exec',dont_inherit=True,optimize=sys.flags.optimize),module.__dict__)
    return module


def optimized_class(replay):
    class Optimized(replay.Replay):
        def __init__(self,args):
            super().__init__(args)
            self.normal_files = {}
            self.products = {}
            self.source_markers = []
            self.r.data.update(format='pattern-scope-optimized-products/1',
                status='preflight-optimized-products-pending',observations=[],
                product_correspondence=[],snapshot_correspondence=[],C_correspondence=[],
                limits='Finite optimized Source admission/API/emission plus exact full product correspondence. '
                    'The original normal-Source 102 Reference/204 native observations are historical, '
                    'not freshly optimized runtime observations. No Reference execution, native compile/run, '
                    'sanitizer, new host/grant-denial control, public CLI/editor, native theorem, cost or whole-agent claim.',
                fresh_execution=dict(Reference=0,native=0,native_builds=0,native_retirements=0),
                reuse_status='pending-complete-product-correspondence')
            self.r.save()

        def run(self,label,argv,*,binary=None,native=False,timeout=180):
            need(binary is None and native is False,'this product gate forbids native construction/execution')
            index = len(self.r.data['commands'])
            need(index < len(self.plan) and self.plan[index]['label'] == label,'unregistered product actor')
            words = list(map(str,argv))
            kind = self.plan[index]['kind']
            if kind == 'Source':
                need(words[0] == self.r.tools['python'] and '--_source' in words,
                     'Source actor bypasses reviewed mode-aware child')
            elif kind == 'Core-check':
                need(words[:2] == [str(ROOT/'core/.lake/build/bin/vive'),'check'] and len(words) == 3,
                     'unexpected Core check command')
            elif kind == 'snapshot':
                need(words[:2] == [str(ROOT/'core/.lake/build/bin/declarations'),'--snapshot'] and len(words) == 3,
                     'unexpected complete query command')
            else:
                need(kind == 'C-export' and len(words) == 7 and words[0] == str(ROOT/'core/.lake/build/bin/nativeC') and
                     words[1] == 'export' and words[3:] ==
                     ['surface_export','vive_r2_entry','--trust-foreign-module',str(self.reader)],
                     'unexpected export/grant or executable')
            return super().run(label,argv,timeout=timeout)

        def normal_path(self,label):
            need(type(label) is str and label.startswith('$RUN_ROOT/'),'normal artifact outside selected root')
            relative = label[len('$RUN_ROOT/'):]
            need(relative and PurePosixPath(relative).as_posix() == relative and
                 '..' not in PurePosixPath(relative).parts and not relative.startswith('/'),
                 'unsafe normal artifact path')
            path = self.args.normal_root/relative
            need(path.resolve() == path and stat.S_ISREG(path.lstat().st_mode),'missing/redirected normal artifact')
            return path

        def normal_read(self,label):
            path = self.normal_path(label)
            before = replay.identity(path)
            raw = path.read_bytes()
            replay.same(replay.identity(path),before,'normal evidence changed while read')
            if label in self.normal_files:
                replay.same(self.normal_files[label]['blob'],replay.blob(raw),'normal evidence bytes changed')
            else:
                self.normal_files[label] = dict(path=str(path),bytes=len(raw),blob=replay.blob(raw),identity=before)
                self.r.identities[path] = before
            return raw

        def original_path(self,label):
            self.normal_path(label)  # Validate selected physical correspondence; never read the old live path.
            return self.normal_audit.original_run+label[len('$RUN_ROOT'):]

        def prepare_normal(self):
            a = self.args
            need(sys.flags.optimize == 1,'this gate requires outer python -O (exactly optimize1)')
            for value in (a.audit_revision,a.normal_report_blob):
                self.rt.immutable(value)
            need(a.normal_root.resolve() == a.normal_root and a.normal_root.is_dir() and
                 a.first_attempt.resolve() == a.first_attempt and a.first_attempt.is_dir(),
                 'explicit canonical normal02/normal01 evidence directories required')
            need(a.normal_origin_root.is_absolute() and '..' not in a.normal_origin_root.parts,
                 'explicit canonical original path basis required')
            self.r.bind(a.source_revision,HERE+'optimized.py')
            self.r.bind(a.audit_revision,AUDIT)
            need(a.core_review_git == REVIEW and a.core_review_blob == REVIEW_BLOB and
                 self.review['reviewed_core_tree'] == CORE_TREE,'wrong fixed fresh-build/current intake')
            replay.same(self.r.git('rev-parse',a.source_revision+':surface/compiler').strip(),
                        self.r.git('rev-parse',NORMAL+':surface/compiler').strip(),
                        'Source compiler differs from qualified normal7c tree')
            replay.same(self.r.git('rev-parse',a.source_revision+':'+REPLAY).strip(),
                        self.r.git('rev-parse',APPROVED_REPLAY+':'+REPLAY).strip(),'unreviewed current replay body')
            for path in [*replay.HELPERS.values(),replay.OLD+'runtime.py',replay.ADIR+'adapters.py',
                         replay.OLD+'reference.py','surface/tests/results/Reference.lean']:
                replay.same(self.r.git('rev-parse',a.source_revision+':'+path).strip(),
                            self.r.git('rev-parse',NORMAL+':'+path).strip(),'normal runtime helper changed')
            report = self.normal_read('$RUN_ROOT/report.json')
            replay.same(replay.blob(report),a.normal_report_blob,'wrong independently selected normal02 report')
            self.auditor = load(AUDIT,a.audit_revision,'_pattern_optimized_saved_auditor')
            # Full independent literal/actor/stream/product/retirement recount,
            # including the separately preserved zero-target normal01 failure.
            self.normal_audit = self.auditor.Audit(a.normal_root,a.normal_origin_root)
            audit = self.normal_audit
            audit.preflight(); audit.admissions_run(); audit.runtime_run()
            result = audit.finish()
            result['first_attempt'] = self.auditor.first_attempt(a.first_attempt,a.normal_origin_root)
            replay.same([result[k] for k in ('status','actors','Reference','native','retirements')],
                        ['passed-offline-normal02-pattern-scope',809,102,204,52],'full normal audit did not pass')
            replay.same(audit.groups,self.groups,'normal/fresh independent literal group correspondence differs')
            self.normal_commands = {row['label']:row for row in audit.commands}
            need(len(self.normal_commands) == 809,'ambiguous normal actor identities')
            self.r.data['normal_prerequisite'] = dict(source_revision=NORMAL,
                report=self.normal_files['$RUN_ROOT/report.json'],externally_selected_report_blob=a.normal_report_blob,
                selected_root=str(a.normal_root),first_attempt=str(a.first_attempt),origin_root=str(a.normal_origin_root),
                audit_revision=a.audit_revision,audit_path=AUDIT,audit_blob=self.r.git('rev-parse',a.audit_revision+':'+AUDIT).strip(),
                complete_saved_audit=result,authority='Root-selected report blob and auditor revision, not offered status alone')
            self.r.data['compiler_correspondence'] = dict(normal=NORMAL,current=a.source_revision,
                tree=self.r.git('rev-parse',a.source_revision+':surface/compiler').strip(),
                mode_fix_revision=MODE_FIX,approved_replay_revision=APPROVED_REPLAY,
                historical_mode_diff=self.r.git('diff',NORMAL,MODE_FIX,'--',REPLAY),
                current_profile_diff=self.r.git('diff',MODE_FIX,APPROVED_REPLAY,'--',REPLAY),
                meaning='Same Source compiler bytes; historical mode fix plus separately approved actual fresh-build profile')

        def prepare_plan(self):
            actors = []
            def add(label,kind):
                actors.append(dict(label=label,kind=kind))
            for name in ('reader','word_group','migration','variant'):
                add('provider-'+name+'-check','Core-check');add('provider-'+name+'-snapshot','snapshot')
            for case in self.packet['cases']:
                if 'entry' in case:
                    continue
                name = case['id']; add(name,'Source')
                if case['expected']['admission'] == 'checked':
                    for style in ('inline','shared'):
                        add(name+'-'+style+'-emit','Source');add(name+'-'+style+'-Core-check','Core-check')
                        add(name+'-'+style+'-snapshot','snapshot')
            for policy in ('keep','replace'):
                add('WordGroup-flag-off-'+policy,'Source')
            seen = set()
            for index,group in enumerate(self.groups,1):
                if group['source'] not in seen:
                    add('source-'+str(index)+'-check','Source');seen.add(group['source'])
                add('source-'+str(index)+'-api','Source')
                for style in ('inline','shared'):
                    name = 'unit-%02d-%s'%(index,style)
                    add(name+'-emit','Source');add(name+'-check','Core-check')
                    add(name+'-snapshot','snapshot');add(name+'-export','C-export')
            for name in ('reader','word_group','migration','variant'):
                add('provider-'+name+'-final-check','Core-check');add('provider-'+name+'-final-snapshot','snapshot')
            replay.same([len(actors),len({x['label'] for x in actors}),sum(x['kind']=='Source' for x in actors),
                         sum(x['kind'] in ('Core-check','snapshot') for x in actors),sum(x['kind']=='C-export' for x in actors)],
                        [157,157,59,72,26],'incorrect optimized target plan')
            self.plan = actors
            self.r.data['planned'] = dict(target_actors=157,Source=59,Core_check_and_snapshot=72,C_exports=26,
                emissions=28,source_maps=28,runtime_units=26,Reference=0,native=0,native_ELFs=0)
            self.r.data['actor_plan'] = deepcopy(actors)
            self.keep(self.r.out/'optimized-plan.json',json.dumps(dict(actors=actors,
                planned=self.r.data['planned']),sort_keys=True)+'\n','pre-target-optimized-product-plan')

        def prepare_providers(self):
            # Parent preflight calls this before its first target. Replace its
            # historical809 plan before any actual check/query can be attempted.
            self.r.data['planned'] = None
            self.prepare_normal()
            self.prepare_plan()
            self.providers = {}
            for name in ('reader','word_group','migration','variant'):
                offered = self.normal_audit.providers[name]
                closure = [(self.normal_path(path),self.normal_read(path).decode('utf-8'))
                           for path,_ in offered['closure']]
                root = self.normal_path(offered['root'])
                self.providers[name] = dict(root=root,closure=closure,interface=offered['interface'])
                self.check(root,'provider-'+name+'-check')
                value = self.snapshot(root,'provider-'+name+'-snapshot',closure)
                replay.same(value['interface'],offered['interface'],'fresh complete provider interface differs')
                canonical = (json.dumps(value['interface'],sort_keys=True,ensure_ascii=False,
                    separators=(',',':'),allow_nan=False)+'\n').encode()
                expected = self.review['provider_profiles'][name]['interface']
                replay.same([len(canonical),replay.blob(canonical),hashlib.sha256(canonical).hexdigest()],
                            [expected[k] for k in ('bytes','blob','sha256')],'fixed full provider identity differs')
                self.providers[name]['snapshot'] = self.r.out/'snapshots'/('provider-'+name+'-snapshot.json')
                self.r.data['provider_profiles'][name] = dict(root=str(root),source_count=len(closure),
                    snapshot=str(self.providers[name]['snapshot']),interface_identity=expected,
                    sources=[dict(path=str(path),bytes=len(text.encode()),blob=replay.blob(text.encode())) for path,text in closure])
                self.valid()
            self.reader = self.providers['reader']['root']
            self.r.h['codec'].provider_abi(self.providers['reader']['interface'],'reader')

        def source(self,action,source,profile,label,**options):
            done = super().source(action,source,profile,label,**options)
            old = self.normal_commands[label]
            for channel in ('stdout','stderr'):
                saved = self.normal_read(old[channel]['path'])
                fresh = getattr(done,channel)
                replay.same(self.rt.decode(fresh.decode()) if fresh else None,
                            self.rt.decode(saved.decode()) if saved else None,'complete Source reply differs from audited normal')
            replay.same(done.returncode,old['returncode'],'Source refusal/success outcome differs')
            evidence = self.r.out/'python-modes'/(label+'.json')
            marker = self.rt.decode(evidence.read_text())
            need(type(marker['optimization']) is int and marker['optimization'] == marker['expected'] == 1 and
                 marker['compiler_modules_loaded'] == [],'missing actual optimized preimport mode')
            self.source_markers.append(dict(label=label,evidence=str(evidence),actual=marker))
            if action == 'emit':
                core = options['output'];normal_core = old['argv'][old['argv'].index('--output')+1]
                previous = self.normal_read(normal_core).decode('utf-8')
                old_path = self.normal_path(normal_core);provider = self.providers[profile]['root']
                projected,changes = self.rt.project_imports(previous,str(old_path),str(core),str(provider),str(provider))
                need(core.read_bytes() == projected.encode('utf-8'),'fresh Core differs beyond reversible import projection')
                mapping = normal_core.removesuffix('.vive')+'.map.json'
                need(core.with_suffix('.map.json').read_bytes() == self.normal_read(mapping),'entire source-map bytes differ')
                proof = dict(normal_core=str(old_path),fresh_core=str(core),provider=str(provider),changes=changes,
                    normal_blob=replay.blob(previous.encode()),fresh_blob=replay.blob(projected.encode()),
                    map_blob=replay.blob(self.normal_read(mapping)),reverse='project_imports recovered every original byte',
                    allowed_change='relative import lines only; provider root is reused')
                self.keep(core.parent/'normal-import-projection.json',json.dumps(proof,sort_keys=True)+'\n',
                          'reversible-normal-to-optimized-import-projection')
                self.products[core] = dict(normal=normal_core,profile=profile,projection=projected)
                self.r.data['product_correspondence'].append(proof)
            return done

        def snapshot(self,path,label,closure):
            value = super().snapshot(path,label,closure)
            old = self.rt.decode(self.normal_read('$RUN_ROOT/snapshots/'+label+'.json').decode())
            if path in self.products:
                product = self.products[path]
                normal_core = product['normal'];profile = product['profile']
                expected_sources = [[self.original_path(normal_core),self.normal_read(normal_core).decode('utf-8')]]
                expected_sources += [[self.original_path(p),self.normal_read(p).decode('utf-8')]
                                     for p,_ in self.normal_audit.providers[profile]['closure']]
                replay.same(old['entry'],self.original_path(normal_core),'normal snapshot entry mismatch')
            else:
                names = [name for name,p in self.providers.items() if p['root'] == path]
                need(len(names) == 1,'unknown provider snapshot root')
                profile = names[0]
                expected_sources = [[self.original_path(p),self.normal_read(p).decode('utf-8')]
                                    for p,_ in self.normal_audit.providers[profile]['closure']]
                replay.same(old['entry'],expected_sources[0][0],'normal provider entry mismatch')
            replay.same(old['sources'],expected_sources,'normal complete snapshot sources differ')
            expected = deepcopy(old)
            expected['entry'] = str(path)
            expected['sources'] = [[str(p),text] for p,text in closure]
            replay.same(value,expected,'complete snapshot differs beyond explicit paired entry/source/import relocation')
            self.r.data['snapshot_correspondence'].append(dict(label=label,profile=profile,
                normal='$RUN_ROOT/snapshots/'+label+'.json',fresh=str(self.r.out/'snapshots'/(label+'.json')),
                substitutions='only entry and complete ordered source tuples; entire interface untouched'))
            return value

        def runtime(self):
            r = self.r;seen = set()
            for index,group in enumerate(self.groups,1):
                source = ROOT/replay.HERE/group['source'];profile = group['profile'];p = self.providers[profile]
                if source not in seen:
                    value = self.rt.decode(self.success(self.source('check',source,profile,'source-'+str(index)+'-check')))
                    replay.same(value,self.normal_audit.check_literal(profile),'complete optimized Source check differs')
                    self.valid();seen.add(source)
                actual = self.rt.decode(self.success(self.source('api',source,profile,'source-'+str(index)+'-api',entry=group['entry'])))
                replay.same(actual,self.api_literal(group),'independent selected API differs');self.valid()
                for style in ('inline','shared'):
                    label = 'unit-%02d-%s'%(index,style);directory = r.out/label;directory.mkdir()
                    core = directory/'client.vive';arity = len(group['rows'][0]['inputs'])
                    need(all(len(row['inputs']) == arity for row in group['rows']),'heterogeneous callable width')
                    self.success(self.source('emit',source,profile,label+'-emit',entry=group['entry'],style=style,output=core));self.valid()
                    r.retain(core,role='fresh-optimized-Source-Core');r.retain(core.with_suffix('.map.json'),role='fresh-optimized-source-map')
                    self.check(core,label+'-check')
                    snapshot = self.snapshot(core,label+'-snapshot',[(core,core.read_text()),*p['closure']])
                    self.validate_product(snapshot,profile,arity,style);self.valid()
                    r.data['units'].append(dict(id=label,source=group['source'],profile=profile,entry=group['entry'],
                        policy=group['policy'],treatment=group['treatment'],style=style,core=str(core),rows=deepcopy(group['rows'])))
                    argv = [ROOT/'core/.lake/build/bin/nativeC','export',core,'surface_export','vive_r2_entry',
                            '--trust-foreign-module',self.reader]
                    generated = self.success(self.run(label+'-export',argv))
                    r.h['codec'].check_c_abi(generated,arity)
                    saved = self.normal_read('$RUN_ROOT/'+label+'/generated.c')
                    need(generated.encode('utf-8') == saved,'entire generated C bytes differ; runtime reuse unavailable')
                    self.keep(directory/'generated.c',generated,'actual-optimized-typed-Result2-C-export')
                    r.data['C_correspondence'].append(dict(unit=label,input_words=arity,style=style,
                        bytes=len(saved),blob=replay.blob(saved),exact_declaring_grant=str(self.reader),whole_bytes_equal=True))
                    self.valid()

        def finish(self):
            r = self.r
            for name,p in self.providers.items():
                self.check(p['root'],'provider-'+name+'-final-check')
                value = self.snapshot(p['root'],'provider-'+name+'-final-snapshot',p['closure'])
                replay.same(value['interface'],p['interface'],'final full provider interface changed');self.valid()
            final_tools = []
            for path,expected in self.actual_elfs.items():
                actual = r.h['focus'].elf(path)
                replay.same(actual,expected,'final approved fresh Core ELF differs')
                final_tools.append(actual)
            replay.same([len(r.data['commands']),len(self.validated),len(self.source_markers),len(self.products),
                         len(r.data['C_correspondence']),len(r.data['snapshot_correspondence']),len(r.data['units']),len(r.data['admissions'])],
                        [157,157,59,28,26,36,26,11],'incomplete optimized product gate')
            need(all(row['validated'] for row in r.data['commands']),'unvalidated target actor')
            replay.same([r.data['observations'],r.owned,list(r.retired),r.data['cleanup']],[[],[],[],[]],
                        'unexpected Reference/native execution/build/retirement')
            # Recheck the full old receipt after reuse, not just its offered pass flag.
            final = self.auditor.audit(self.args.normal_root,self.args.normal_origin_root,self.args.first_attempt)
            replay.same(final,r.data['normal_prerequisite']['complete_saved_audit'],'historical normal evidence changed')
            r.guard('final')
            r.data.update(status='passed-optimized-pattern-scope-product-correspondence',counts_executed=True,
                completed_actors=157,validated_actors=157,Source_mode_markers=self.source_markers,
                reused_normal_files=list(self.normal_files.values()),remaining_outputs=[],
                final_Core_ELFs=final_tools,
                reuse_status='historical-normal-102-Reference-204-native-by-exact-product-identity-only',
                historical_reused=dict(source_revision=NORMAL,Reference=102,native=204,
                    report_blob=self.args.normal_report_blob,not_fresh_optimized_observations=True))
            r.save()

    return Optimized


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('source-revision','audit-revision','normal-report-blob','lake'):
        parser.add_argument('--'+name,required=True)
    for name in ('normal-root','first-attempt','build-report','reader-report','transport-report','artifacts'):
        parser.add_argument('--'+name,required=True,type=Path)
    parser.add_argument('--normal-origin-root',type=Path,default=ROOT)
    parser.add_argument('--cc',default='/usr/sbin/clang')  # Recorded installation only; never executed here.
    args = parser.parse_args()
    need(sys.flags.optimize == 1,'invoke this gate with python -O')
    for value in (args.source_revision,args.audit_revision,args.normal_report_blob):
        need(re.fullmatch('[0-9a-f]{40}',value),'full externally selected immutable identity required')
    args.core_review_git,args.core_review_blob,args.core_review_path = REVIEW,REVIEW_BLOB,HERE+'core-intake-refresh.json'
    for name in ('normal_root','first_attempt','build_report','reader_report','transport_report','artifacts'):
        setattr(args,name,getattr(args,name).absolute())
    need(Path(__file__).resolve() == ROOT/HERE/'optimized.py','promote/freeze receiver before use')
    replay = load(REPLAY,args.source_revision,'_pattern_optimized_replay')
    instance = None
    try:
        instance = optimized_class(replay)(args)
        instance.preflight();instance.admissions();instance.runtime();instance.finish()
    except BaseException as error:
        if instance is not None:
            instance.r.fail(error,instance.stage)
            instance.r.data['status'] = 'failed-optimized-pattern-scope-product-correspondence'
            instance.r.save()
        raise
    print('passed-optimized-pattern-scope-product-correspondence')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
