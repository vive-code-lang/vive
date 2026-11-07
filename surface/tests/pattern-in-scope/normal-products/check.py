#!/usr/bin/env python3
"""Root-run normal Source product gate. Private/unrun until promoted and frozen."""
import argparse
from copy import deepcopy
import hashlib
import importlib.util
import json
from pathlib import Path, PurePosixPath
import stat
import subprocess
import sys

sys.dont_write_bytecode = True
ROOT = next(p for p in Path(__file__).resolve().parents if (p/'surface/AGENTS.md').is_file())
HERE = 'surface/tests/pattern-in-scope/'
PUBLIC = HERE+'normal-products/check.py'
REVIEW_PATH = HERE+'normal-products/compiler-review.json'
AUDIT_PATH = HERE+'audit.py'
REPLAY_PATH = HERE+'replay.py'
LEGACY = 'surface/tests/pattern-scope-composition/replay.py'
BASELINE = 'fbdfa48b58332ddb9609f63fa8a54d77f275aa64'
APPROVAL = '82309b561a213af02744c0fa1cb379186d00dbb1'
INTAKE = '7b33caca835a4dd42c58e4c384dbdfc2f7f81222'
BUILD = 'fbc5e80fc795024f12d9307a948958c1de44eb11'
CORE_TREE = 'df85702d674e12560e51cd8d0bc0000deaf414a5'
CHANGED = 'surface/compiler/failure_scopes.py'
PYTHON_TOOL = '$VIVE_ROOT/.venv/bin/python'
CC_TOOL = '/usr/sbin/clang'


def need(value, message):
    if not value: raise ValueError(message)


def blob(raw): return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
def pin(value):
    need(type(value) is str and len(value) == 40 and all(c in '0123456789abcdef' for c in value), 'full immutable Git identity required')
    return value


def git(*args):
    need(args and args[0] in ('show','rev-parse','ls-tree','diff'), 'only immutable Git data reads here')
    done = subprocess.run(['git',*args],cwd=ROOT,capture_output=True,timeout=60)
    need(done.returncode == 0 and not done.stderr,'immutable Git data read failed')
    return done.stdout


def load(relative, revision, name):
    """Reviewed ordinary helper, direct committed bytes; no pyc fallback."""
    raw = git('show',pin(revision)+':'+relative); path = ROOT/relative
    need(path.resolve() == path and stat.S_ISREG(path.lstat().st_mode) and path.read_bytes() == raw,
         'current helper differs from selected Git source: '+relative)
    need(name not in sys.modules,'reused helper module')
    module = importlib.util.module_from_spec(importlib.util.spec_from_file_location(name,path))
    sys.modules[name] = module
    exec(compile(raw,str(path),'exec',dont_inherit=True,optimize=sys.flags.optimize),module.__dict__)
    return module


def product_class(current, old):
    class Products(current.driver_class(old)):
        def __init__(self,args):
            # #316 recorder-only initializer; no inherited preflight/setup.
            super().__init__(args)
            self.baseline_files = {}; self.products = {}; self.markers = []
            self.r.data.update(format='pattern-in-scope-normal-products/1',status='preflight-products-pending',
                phase='normal-Source-products',planned=None,actor_plan=[],product_correspondence=[],
                snapshot_correspondence=[],C_correspondence=[],reuse_status='pending-complete-correspondence',
                fresh_execution=dict(Reference=0,native=0,native_builds=0,native_retirements=0),
                limits='Finite normal Source products after one Root-reviewed Source fix. Historical optimized '
                    '352 Reference/704 native observations are reused only by complete Core/map/snapshot/C identity. '
                    'No fresh Reference/native/build/retirement, sanitizer, normal CLI/editor, cost/performance, '
                    'execution authentication, native theorem, public fact/edit basis or whole-agent claim.')
            self.r.save()

        def baseline_path(self, logical):
            need(type(logical) is str and logical.startswith('$RUN_ROOT/'),'only selected baseline run-local evidence')
            relative = logical[len('$RUN_ROOT/'):]
            need(relative and PurePosixPath(relative).as_posix() == relative and
                 not relative.startswith('/') and '..' not in PurePosixPath(relative).parts,'unsafe baseline member')
            path = self.args.baseline_root/relative
            need(path.resolve() == path and stat.S_ISREG(path.lstat().st_mode),'redirected/nonregular baseline member')
            return path

        def baseline_read(self, logical):
            path = self.baseline_path(logical); before = old.identity(path); raw = path.read_bytes()
            self.equal(old.identity(path),before,'baseline member changed during read')
            fact = dict(bytes=len(raw),blob=blob(raw),identity=before)
            if logical in self.baseline_files:
                self.equal(self.baseline_files[logical],fact,'selected baseline member changed')
            else:
                self.baseline_files[logical] = fact; self.r.identities[path] = before
            return raw

        def full_baseline_audit(self):
            a = self.args
            options = argparse.Namespace(artifacts=a.baseline_root,producer=BASELINE,
                origin_root=a.baseline_origin_root,source_optimize=1,variant=True,
                python_tool=PYTHON_TOOL,cc_tool=CC_TOOL)
            reader = self.auditor.Audit(options)
            reader.preflight(); reader.admission_run(); reader.runtime_run(); result = reader.finish()
            self.equal([result[k] for k in ('status','producer','actors','units','Reference','native','retirements')],
                ['passed-independent-saved-pattern-in-scope',BASELINE,2612,80,352,704,160],'independent complete baseline audit')
            return reader,result

        def record(self, revision, path):
            rows = self.r.git('ls-tree',revision,'--',path).strip().splitlines()
            need(len(rows) == 1,'missing/ambiguous reviewed Git input')
            head,actual = rows[0].split('\t'); mode,kind,obj = head.split()
            self.equal(actual,path,'Git input path identity')
            return dict(path=path,mode=mode,kind=kind,object=obj)

        def compiler_review(self):
            a = self.args
            value = self.approval(a.compiler_review_git,REVIEW_PATH,a.compiler_review_blob)
            self.equal(set(value),set('schema status baseline after_revision compiler_before compiler_after changed_paths unchanged_inputs reason'.split()),
                       'closed compiler review envelope')
            self.equal([value[k] for k in ('schema','status','baseline')],
                ['pattern-in-scope-normal-products-compiler-review/1','Root-reviewed-closed-Source-fix',BASELINE],
                'wrong externally selected compiler review')
            after = pin(value['after_revision'])
            need(type(value['reason']) is str and value['reason'],'missing reviewed Source fix rationale')
            for revision,key in ((BASELINE,'compiler_before'),(after,'compiler_after'),(a.source_revision,'compiler_after')):
                self.equal(self.r.git('rev-parse',revision+':surface/compiler').strip(),value[key], 'reviewed compiler tree differs')
            self.equal(self.r.git('diff','--name-only','--no-renames',BASELINE,after,'--','surface/compiler').splitlines(),
                       [CHANGED],'review is limited to exactly one Source fix file')
            self.equal(self.r.git('diff','--name-only','--no-renames',BASELINE,a.source_revision,'--','surface/compiler').splitlines(),
                       [CHANGED],'running compiler delta differs from fixed review')
            expected = dict(path=CHANGED)
            for revision,key in ((BASELINE,'before'),(after,'after')):
                record = self.record(revision,CHANGED); need((record['mode'],record['kind']) == ('100644','blob'),'Source fix must be an ordinary file')
                expected[key] = {k:v for k,v in record.items() if k != 'path'}
            need(expected['before']['object'] != expected['after']['object'],'review does not name a real Source change')
            self.equal(value['changed_paths'],[expected],'reviewed exact Source postimage differs')
            paths = list(dict.fromkeys(['core','surface/tools','surface/vive',REPLAY_PATH,HERE+'packet.py',
                LEGACY,*old.HELPERS.values(),old.OLD+'runtime.py',old.ADIR+'adapters.py',old.OLD+'reference.py',
                'surface/tests/results/Reference.lean']))
            unchanged = [self.record(BASELINE,path) for path in paths]
            self.equal(value['unchanged_inputs'],unchanged,'complete fixed noncompiler input inventory differs')
            for revision in (after,a.source_revision):
                for row in unchanged: self.equal(self.record(revision,row['path']),row,'unreviewed tool/Core/helper change')
            self.equal(self.r.git('rev-parse',a.source_revision+':core').strip(),CORE_TREE,'wrong current Core tree')
            self.frozen(BASELINE,CHANGED); self.frozen(after,CHANGED)
            self.r.bind(a.source_revision,CHANGED)
            self.keep(self.r.out/'reviewed-compiler.patch',self.r.git('diff','--no-ext-diff','--no-renames',BASELINE,after,'--',CHANGED),
                      'exact-Root-reviewed-Source-fix-diff')
            self.r.data['compiler_correspondence'] = dict(review_git=a.compiler_review_git,
                review_path=REVIEW_PATH,review_blob=a.compiler_review_blob,complete_review=value,
                meaning='One explicit reviewed Source fix; all other compiler/Core/tools/selected helper inputs unchanged')

        def make_plan(self):
            actors = []
            def add(label,kind): actors.append(dict(label=label,kind=kind))
            for name in ('reader','variant'):
                add('provider-'+name+'-check','Core-check'); add('provider-'+name+'-snapshot','snapshot')
            for row in self.refusals: add('admission-'+row['id'],'Source')
            seen = set()
            for i,g in enumerate(self.groups,1):
                if g['source'] not in seen:
                    add('source-'+str(i)+'-check','Source'); add('source-'+str(i)+'-full-api','Source'); seen.add(g['source'])
                add('source-'+str(i)+'-selected-api','Source')
                for style in ('inline','shared'):
                    label = 'unit-%02d-%s'%(i,style)
                    for suffix,kind in [('emit','Source'),('check','Core-check'),('snapshot','snapshot'),('export','C-export')]: add(label+'-'+suffix,kind)
            for name in ('reader','variant'):
                add('provider-'+name+'-final-check','Core-check'); add('provider-'+name+'-final-snapshot','snapshot')
            self.equal([len(actors),len({r['label'] for r in actors}),*[sum(r['kind'] == kind for r in actors)
                       for kind in ('Source','Core-check','snapshot','C-export')]], [452,452,204,84,84,80],'independent finite fresh plan')
            self.plan = actors; self.labels = [row['label'] for row in actors]
            self.r.data['planned'] = dict(target_actors=452,Source=204,Core_checks=84,snapshots=84,C_exports=80,
                sources=34,units=80,full_APIs=34,selected_APIs=40,refusals=16,Reference=0,native=0,native_ELFs=0)
            self.r.data['actor_plan'] = deepcopy(actors)
            self.keep(self.r.out/'plan.json',json.dumps(actors,indent=2)+'\n','pretarget-exact-product-actor-plan')

        def preflight(self):
            a = self.args; r = self.r
            need(sys.flags.optimize == 0,'normal Source product gate requires parent optimize0')
            for value in (a.source_revision,a.baseline_report_blob,a.audit_revision,a.audit_blob,
                          a.compiler_review_git,a.compiler_review_blob): pin(value)
            need(a.baseline_root.resolve() == a.baseline_root and a.baseline_root.is_dir() and
                 not a.baseline_root.is_relative_to(r.out) and not r.out.is_relative_to(a.baseline_root),'canonical separate baseline tree')
            r.bind(a.source_revision,PUBLIC)
            self.equal(blob(self.baseline_read('$RUN_ROOT/report.json')),a.baseline_report_blob,'Root-selected completed baseline report')
            raw = git('show',a.audit_revision+':'+AUDIT_PATH)
            self.equal(blob(raw),a.audit_blob,'Root-selected independent auditor source')
            path = self.keep(r.out/'saved-auditor.py',raw.decode('utf-8'),'externally-approved-independent-saved-auditor')
            need('_normal_scope_saved_auditor' not in sys.modules,'reused independent auditor module')
            self.auditor = importlib.util.module_from_spec(importlib.util.spec_from_file_location('_normal_scope_saved_auditor',path))
            sys.modules[self.auditor.__name__] = self.auditor
            exec(compile(raw,str(path),'exec',dont_inherit=True,optimize=0),self.auditor.__dict__)
            self.equal = self.auditor.same
            self.baseline,self.audit_result = self.full_baseline_audit()
            self.groups = deepcopy(self.baseline.groups); self.refusals = deepcopy(self.baseline.refusals)
            self.baseline_commands = {row['label']:row for row in self.baseline.commands}
            self.equal(len(self.baseline_commands),2612,'unique audited baseline commands')
            self.compiler_review()
            authority = self.rt.decode(self.frozen(APPROVAL,current.APPROVAL_PATH))['build']
            self.review = self.rt.decode(self.frozen(INTAKE,current.INTAKE_PATH))
            self.equal(authority,self.baseline.approved,'fixed A authority differs from independent baseline')
            self.equal(self.review,self.baseline.review,'fixed B intake differs from independent baseline')
            self.equal([authority['revision'],authority['core_tree']],[BUILD,CORE_TREE],'fixed actual build')
            self.equal(r.tools['python'],PYTHON_TOOL.replace('$VIVE_ROOT',str(ROOT)),'Root-selected normal Source Python path')
            self.equal([a.lake,a.cc],[authority['command'][0],CC_TOOL],'exact selected ordinary tools')
            self.actual_elfs = {}
            for name,expected in zip(('vive','declarations','nativeC'),authority['tool_artifacts']):
                target = ROOT/'core/.lake/build/bin'/name
                self.equal(r.h['focus'].elf(target),expected,'actual installed Core ELF differs from fixed approval')
                self.actual_elfs[target] = expected; r.identities[target] = old.identity(target)
            self.keep(r.out/'actual-build.json',self.baseline_read('$RUN_ROOT/actual-build.json').decode('utf-8'),
                      'fixed-approved-actual-build-from-audited-baseline')
            r.data['actual_Core_ELFs'] = dict(approval_git=APPROVAL,intake_git=INTAKE,
                before=[deepcopy(value) for value in self.actual_elfs.values()])
            a.core_tools_built_from = BUILD; r.data['core_tools_built_from'] = BUILD
            r.data['Core_source_correspondence'] = deepcopy(self.review)
            r.data['baseline_prerequisite'] = dict(producer=BASELINE,report_blob=a.baseline_report_blob,
                selected_root=str(a.baseline_root),origin_root=str(a.baseline_origin_root),audit_revision=a.audit_revision,
                audit_path=AUDIT_PATH,audit_blob=a.audit_blob,complete_saved_audit=self.audit_result,
                authority='External Root report/blob and auditor selection; no status-only admission')
            for group in self.groups: r.bind(group['fixture_git'],HERE+group['source'])
            for row in self.refusals: r.bind(row['fixture_git'],HERE+row['source'])
            self.make_plan()  # No target exists before the distinct452 plan.
            self.prepare_providers(); r.data['status'] = 'running'; r.save()

        @staticmethod
        def equal(a,b,message):
            # Used only until the independently approved strict comparator loads.
            need(type(a) is type(b) and json.dumps(a,sort_keys=True,allow_nan=False) ==
                 json.dumps(b,sort_keys=True,allow_nan=False),message)

        def prepare_providers(self):
            self.providers = {}
            for name in ('reader','variant'):
                old_provider = self.baseline.providers[name]; closure = []
                for logical,_ in old_provider['closure']:
                    raw = self.baseline_read(logical); target = self.r.out/logical[len('$RUN_ROOT/'):]
                    text = raw.decode('utf-8')
                    if target in self.r.protected: self.equal(self.r.protected[target],text,'shared provider bytes')
                    else: self.keep(target,text,'audited-complete-provider-member')
                    closure.append((target,text))
                root = self.r.out/old_provider['root'][len('$RUN_ROOT/'):]
                self.providers[name] = dict(root=root,closure=closure,interface=deepcopy(old_provider['interface']),
                    snapshot=self.r.out/'snapshots'/('provider-'+name+'-snapshot.json'))
                self.check(root,'provider-'+name+'-check'); self.snapshot(root,'provider-'+name+'-snapshot',closure)
                self.r.data['provider_profiles'][name] = dict(root=str(root),sources=[[str(p),t] for p,t in closure],
                    interface=deepcopy(old_provider['interface']))
            self.reader = self.providers['reader']['root']

        def run(self,label,argv,*,binary=None,native=False,timeout=180):
            need(binary is None and native is False,'this product gate forbids Reference/native builds/execution')
            index = len(self.r.data['commands']); need(index < len(self.plan),'unregistered product actor')
            expected = self.plan[index]; self.equal(expected['label'],label,'fresh product actor order')
            words = list(map(str,argv)); kind = expected['kind']
            if kind == 'Source':
                need(words[:3] == [self.r.tools['python'],'-B',str(ROOT/LEGACY)] and words[3] == '--_source', 'mode-aware Source child required')
            elif kind == 'Core-check':
                need(words[:2] == [str(ROOT/'core/.lake/build/bin/vive'),'check'] and len(words) == 3,'unexpected Core actor')
            elif kind == 'snapshot':
                need(words[:2] == [str(ROOT/'core/.lake/build/bin/declarations'),'--snapshot'] and len(words) == 3,'unexpected declaration query')
            else:
                need(kind == 'C-export' and len(words) == 7 and words[:2] == [str(ROOT/'core/.lake/build/bin/nativeC'),'export'] and
                     words[3:] == ['surface_export','vive_r2_entry','--trust-foreign-module',str(self.reader)], 'exact declaring Reader grant required')
            return super().run(label,argv,timeout=timeout)

        def source(self,action,source,profile,label,**options):
            done = super().source(action,source,profile,label,**options)
            previous = self.baseline_commands[label]
            for channel in ('stdout','stderr'):
                old_raw = self.baseline_read(previous[channel]['path']); raw = getattr(done,channel)
                self.equal(self.rt.decode(raw.decode()) if raw else None,
                    self.rt.decode(self.baseline.norm(old_raw.decode())) if old_raw else None,'complete Source/API/refusal reply differs')
            self.equal(done.returncode,previous['returncode'],'Source outcome differs')
            self.markers.append(dict(label=label,evidence=str(self.r.out/'python-modes'/(label+'.json')),optimization=0))
            return done

        def snapshot(self,path,label,closure):
            value = super().snapshot(path,label,closure)
            old_value = self.baseline.data_norm(self.rt.decode(self.baseline_read('$RUN_ROOT/snapshots/'+label+'.json').decode()))
            expected = deepcopy(old_value); expected['entry'] = str(path); expected['sources'] = [[str(p),text] for p,text in closure]
            self.equal(value,expected,'complete snapshot differs beyond explicit paired entry/source/import relocation')
            if path in self.products: self.validate_product(value,'reader',1,self.products[path]['style'])
            self.r.data['snapshot_correspondence'].append(dict(label=label,baseline='$RUN_ROOT/snapshots/'+label+'.json',
                fresh=str(self.r.out/'snapshots'/(label+'.json')),whole_interface_equal=True,
                substitutions='only entry and complete ordered source tuples; interface unchanged'))
            self.valid(); return value

        def admissions(self):
            for row in self.refusals:
                done = self.source('check',ROOT/HERE/row['source'],row['profile'],'admission-'+row['id'],variant=row['profile'] == 'variant')
                need(done.returncode == 2 and not done.stdout,'exact structured Source refusal required')
                value = self.rt.decode(done.stderr.decode())
                for key,expected in row['expected'].items():
                    if key != 'admission': self.equal(value['token_text'] if key == 'token_text' else value['diagnostic'][key],expected,'fixed refusal anchor/cause')
                self.r.data['admissions'].append(dict(case=row['id'],actual=value)); self.valid()

        def products_run(self):
            seen = set(); provider = self.providers['reader']
            for i,g in enumerate(self.groups,1):
                source = ROOT/HERE/g['source']
                if g['source'] not in seen:
                    for action,suffix,literal in [('check','check',{**g['check_literal'],'ownership_validated':True,'experimental_word_outcomes':False}),
                                                  ('api','full-api',g['full_api'])]:
                        value = self.rt.decode(self.success(self.source(action,source,'reader','source-'+str(i)+'-'+suffix)))
                        self.equal(value,literal,'complete frozen Source/API literal'); self.valid()
                    seen.add(g['source'])
                value = self.rt.decode(self.success(self.source('api',source,'reader','source-'+str(i)+'-selected-api',entry=g['entry'])))
                self.equal(value,g['selected_api'],'complete selected API literal'); self.valid()
                for style in ('inline','shared'):
                    label = 'unit-%02d-%s'%(i,style); directory = self.r.out/label; directory.mkdir(); core = directory/'client.vive'
                    self.success(self.source('emit',source,'reader',label+'-emit',entry=g['entry'],style=style,output=core))
                    previous = '$RUN_ROOT/'+label+'/client.vive'; old_text = self.baseline_read(previous).decode('utf-8')
                    projected,changes = self.rt.project_imports(old_text,str(self.baseline_path(previous)),str(core),
                        str(self.baseline_path(self.baseline.providers['reader']['root'])),str(provider['root']))
                    need(core.read_bytes() == projected.encode(),'complete Core differs beyond reversible IMPORT relocation')
                    mapping = previous.removesuffix('.vive')+'.map.json'
                    need(core.with_suffix('.map.json').read_bytes() == self.baseline_read(mapping),'whole source map bytes differ')
                    self.r.retain(core,role='fresh-normal-Source-Core'); self.r.retain(core.with_suffix('.map.json'),role='complete-fresh-normal-Source-map')
                    proof = dict(unit=label,baseline=previous,fresh=str(core),changes=changes,style=style,
                        before_blob=blob(old_text.encode()),after_blob=blob(projected.encode()),map_blob=blob(self.baseline_read(mapping)),
                        reverse='reviewed project_imports restores every original byte; no other rewrite')
                    self.keep(directory/'baseline-import-projection.json',json.dumps(proof,sort_keys=True)+'\n','reversible-baseline-import-projection')
                    self.products[core] = proof; self.r.data['product_correspondence'].append(proof); self.valid()
                    self.check(core,label+'-check'); self.snapshot(core,label+'-snapshot',[(core,core.read_text()),*provider['closure']])
                    generated = self.success(self.run(label+'-export',[ROOT/'core/.lake/build/bin/nativeC','export',core,
                        'surface_export','vive_r2_entry','--trust-foreign-module',self.reader]))
                    self.r.h['codec'].check_c_abi(generated,1); saved = self.baseline_read('$RUN_ROOT/'+label+'/generated.c')
                    need(generated.encode('utf-8') == saved,'complete generated C differs; historical runtime reuse unavailable')
                    self.keep(directory/'generated.c',generated,'actual-complete-normal-typed-Result2-C')
                    self.r.data['C_correspondence'].append(dict(unit=label,bytes=len(saved),blob=blob(saved),style=style,
                        whole_bytes_equal=True,exact_declaring_grant=str(self.reader))); self.valid()
                    self.r.data['units'].append(dict(id=label,source=g['source'],entry=g['entry'],style=style,core=str(core)))

        def finish(self):
            r = self.r
            for name,p in self.providers.items():
                self.check(p['root'],'provider-'+name+'-final-check'); self.snapshot(p['root'],'provider-'+name+'-final-snapshot',p['closure'])
            for path,expected in self.actual_elfs.items(): self.equal(r.h['focus'].elf(path),expected,'final actual Core ELF differs')
            r.data['actual_Core_ELFs']['final'] = [r.h['focus'].elf(path) for path in self.actual_elfs]
            self.equal([row['label'] for row in r.data['commands']],self.labels,'complete fresh actor order')
            self.equal([len(r.data['commands']),len(self.validated),len(self.markers),len(self.products),
                len(r.data['snapshot_correspondence']),len(r.data['C_correspondence']),len(r.data['admissions'])],
                [452,452,204,80,84,80,16],'incomplete correspondence gate')
            need(all(row['validated'] is True for row in r.data['commands']),'unvalidated target actor')
            self.equal([r.data['observations'],r.owned,list(r.retired),r.data['cleanup']],[[],[],[],[]],'unexpected runtime execution/output')
            _,final = self.full_baseline_audit(); self.equal(final,self.audit_result,'complete historical saved audit changed')
            r.guard('final'); r.data.update(status='passed-normal-pattern-in-scope-product-correspondence',
                counts_executed=True,completed_actors=452,validated_actors=452,Source_mode_markers=self.markers,
                selected_baseline_files=self.baseline_files,remaining_outputs=[],
                reuse_status='historical-optimized-352-Reference-704-native-by-complete-products-only',
                historical_reused=dict(producer=BASELINE,report_blob=self.args.baseline_report_blob,Reference=352,native=704,
                    not_fresh_normal_runtime_observations=True)); r.save()

    return Products


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('source-revision','baseline-report-blob','audit-revision','audit-blob','compiler-review-git','compiler-review-blob','lake'):
        parser.add_argument('--'+name,required=True)
    for name in ('baseline-root','artifacts'): parser.add_argument('--'+name,required=True,type=Path)
    parser.add_argument('--baseline-origin-root',type=Path,default=ROOT)
    parser.add_argument('--cc',default=CC_TOOL); args = parser.parse_args()
    need(sys.flags.optimize == 0,'invoke the normal Source gate without -O/-OO')
    need(Path(__file__).resolve() == ROOT/PUBLIC,'promote/freeze this receiver before use')
    for name in ('source_revision','baseline_report_blob','audit_revision','audit_blob','compiler_review_git','compiler_review_blob'): pin(getattr(args,name))
    args.baseline_root = args.baseline_root.absolute(); args.artifacts = args.artifacts.absolute()
    args.baseline_origin_root = args.baseline_origin_root.absolute()
    # Current #316 profile is deliberately unchanged; only its selected methods
    # and recorder initialization are used, never its2612-actor preflight/setup.
    current = load(REPLAY_PATH,BASELINE,'_normal_scope_current_replay')
    old = load(LEGACY,current.HELPER_GIT,'_normal_scope_stable_helper')
    driver = None
    try:
        driver = product_class(current,old)(args); driver.preflight(); driver.admissions(); driver.products_run(); driver.finish()
    except BaseException as error:
        if driver is not None:
            driver.r.fail(error,driver.stage); driver.r.data['status'] = 'failed-normal-pattern-in-scope-product-correspondence'; driver.r.save()
        raise
    print('passed-normal-pattern-in-scope-product-correspondence'); return 0


if __name__ == '__main__': raise SystemExit(main())
