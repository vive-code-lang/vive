"""Finite module values and actual edited-helper runtime: 70 target actors.

Select completed 157/58 prerequisite receipts and full producer/report identities
explicitly. The original normal809 audit remains independent; the finite58
receipt loader does not claim an independent full semantic audit of CLI replies.
The successful 5d8 incremental build reused the installed executable identities.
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

ROOT=next(p for p in Path(__file__).resolve().parents if (p/'surface/AGENTS.md').is_file())
HERE='surface/tests/pattern-scope-composition/'
BUILD='5d8dd9d14ad0ee5f5df065f4926bcf4e2762dce5'
TREE='f98cf8aa54e78a6624b172588fe17af15c31c8b1'
AUDIT='e2ad2989f829a49718b87ee622823510de941477'
NORMAL_BLOB='c047b83c5a2e30367f3e35af22e21f30da173c2f'
REPLAY_PROFILE='d5801e3a7feaca95b6f39e216d476ce6f16170ea'
APPROVAL='5266bb8dd8a96a1c3121dc137229376d2226d1d1'
REVIEW='d5801e3a7feaca95b6f39e216d476ce6f16170ea'
REVIEW_BLOB='498e9b1dabf106160c66681662f30f1be030364e'


def need(v,m):
    if not v:raise ValueError(m)


def same(a,b,m):
    need(json.dumps(a,sort_keys=True,allow_nan=False)==json.dumps(b,sort_keys=True,allow_nan=False),m)


def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def git(*a):return subprocess.check_output(['git',*a],cwd=ROOT,timeout=60)


def load(path,pin,name):
    raw=git('show',pin+':'+path);p=ROOT/path
    need(p.resolve()==p and p.read_bytes()==raw and name not in sys.modules,'unapproved/reused source: '+path)
    m=importlib.util.module_from_spec(importlib.util.spec_from_file_location(name,p));sys.modules[name]=m
    exec(compile(raw,str(p),'exec',dont_inherit=True,optimize=sys.flags.optimize),m.__dict__);return m


def actor_plan():
    p=['initial-Reader-check','initial-Reader-snapshot']
    def references(label,n):
        for i in range(1,n+1):
            prefix=label+'-Reference-'+str(i)
            p.extend([prefix+'-reader-check',prefix+'-client-check',prefix])
    for style in ('inline','shared'):
        label='module-'+style;p.extend([label+'-Core-check',label+'-snapshot']);references(label,2)
        for mode in ('O0','O2'):p.extend([label+'-'+mode+'-build',label+'-'+mode+'-1',label+'-'+mode+'-2'])
    p.extend(['edited-provider-check','edited-provider-snapshot','edited-Source-check','edited-API'])
    for style in ('inline','shared'):
        label='edited-'+style;p.extend([label+'-emit',label+'-Core-check',label+'-snapshot',label+'-export']);references(label,3)
        p.extend([label+'-O2-build',*[label+'-O2-'+str(i) for i in range(1,4)]])
    p.extend(['final-Reader-check','final-Reader-snapshot']);need(len(p)==len(set(p))==70,'fixed70 plan');return p


class Receipt:
    """Root-selected exact producer/report; map only recorded run-local files."""
    def __init__(self,c,root,pin,expected,kind):
        self.c=c;self.root=root;self.kind=kind
        need(root.resolve()==root and root.is_dir(),'canonical prerequisite root')
        raw=self.read('report.json');need(blob(raw)==expected,'wrong externally selected '+kind+' report blob')
        self.r=c.rt.decode(raw.decode());same(self.r['source_revision'],pin,'prerequisite producer Git')
        producer=HERE+('optimized.py' if kind=='optimized' else 'normal-tools/check.py')
        c.r.bind(pin,producer)  # Exact reviewed producer, not mutable-latest code.
        self.original=(ROOT/self.r['artifacts_relative'] if kind=='optimized' else Path(self.r['edited_runtime_handoff']['path']).parent)
        c.keep(c.r.out/'prerequisites'/(kind+'-report.json'),raw.decode(),'Root-selected-exact-prerequisite')
        c.r.identities[root/'report.json']=self.identity(root/'report.json')

    def identity(self,p):
        s=p.lstat();need(p.resolve()==p and stat.S_ISREG(s.st_mode),'redirected prerequisite file')
        return [s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns,s.st_mode,s.st_uid,s.st_nlink]

    def read(self,relative):
        need(relative and not relative.startswith('/') and '..' not in PurePosixPath(relative).parts,'bad receipt member')
        p=self.root/relative;before=self.identity(p);raw=p.read_bytes();same(self.identity(p),before,'prerequisite changed')
        if hasattr(self,'c'):self.c.r.identities[p]=before
        return raw

    def path(self,label):
        label=str(label).replace('$VIVE_ROOT',str(ROOT)).replace('$RUN_ROOT',str(self.original))
        p=Path(label);need(p.is_relative_to(self.original),'prerequisite path outside recorded run')
        return p.relative_to(self.original).as_posix()

    def data(self,info):
        raw=self.read(self.path(info['path']));same([len(raw),blob(raw)],[info['bytes'],info['blob']],'complete raw stream digest')
        return raw

    def restore(self,value):
        text=json.dumps(value,allow_nan=False).replace('$RUN_ROOT',str(self.original)).replace('$VIVE_ROOT',str(ROOT))
        return self.c.rt.decode(text)

    def commands(self,n):
        r=self.r;need(len(r['commands'])==n and len({x['label'] for x in r['commands']})==n,'prerequisite command completeness')
        need(r['first_failure'] is None and all(x['outcome']=='completed' and x['validated'] is True for x in r['commands']),
             'prerequisite attempted/incomplete/unvalidated actors')
        for row in r['commands']:
            for channel in ('stdout','stderr'):self.data(row[channel])
            need(type(row['returncode']) is int and type(row['timeout']) is int and row['timeout']>0,'command status/type')
        return {x['label']:x for x in r['commands']}


def prerequisites(c,args,audit):
    # Existing independent809 reader supplies all original literals/products.
    report=args.normal_root/'report.json';before=replay_identity(report);raw=report.read_bytes()
    same(replay_identity(report),before,'original report changed before admission')
    need(blob(raw)==NORMAL_BLOB,'fixed Root-selected original normal02 report before auditor work')
    c.r.identities[report]=before
    normal=audit.Audit(args.normal_root,ROOT);normal.preflight();normal.admissions_run();normal.runtime_run()
    result=normal.finish();result['first_attempt']=audit.first_attempt(args.first_attempt,ROOT)
    class Normal:
        def __init__(self):self.audit=normal
        def normal_read(self,label):
            need(label.startswith('$RUN_ROOT/'),'normal member selection')
            p=args.normal_root/label[len('$RUN_ROOT/'):];s=c.r.h['focus'].blob(p.read_bytes())
            need(p.resolve()==p and stat.S_ISREG(p.lstat().st_mode),'normal member redirected')
            c.r.identities[p]=replay_identity(p);raw=p.read_bytes();need(blob(raw)==s,'normal member changed');return raw
        def original_path(self,label):self.normal_read(label);return normal.original_run+label[len('$RUN_ROOT'):]
    n=Normal()
    opt=Receipt(c,args.optimized_root,args.optimized_producer,args.optimized_report_blob,'optimized')
    oc=opt.commands(157)
    expected=[]
    for name in ('reader','word_group','migration','variant'):expected.extend(['provider-'+name+'-check','provider-'+name+'-snapshot'])
    for case in normal.packet['cases']:
        if 'entry' in case:continue
        expected.append(case['id'])
        if case['expected']['admission']=='checked':
            for style in ('inline','shared'):expected.extend([case['id']+'-'+style+'-'+suffix for suffix in ('emit','Core-check','snapshot')])
    expected.extend(['WordGroup-flag-off-keep','WordGroup-flag-off-replace']);seen=set()
    for i,g in enumerate(normal.groups,1):
        if g['source'] not in seen:expected.append('source-'+str(i)+'-check');seen.add(g['source'])
        expected.append('source-'+str(i)+'-api')
        for style in ('inline','shared'):expected.extend(['unit-%02d-%s-%s'%(i,style,suffix) for suffix in ('emit','check','snapshot','export')])
    for name in ('reader','word_group','migration','variant'):expected.extend(['provider-'+name+'-final-check','provider-'+name+'-final-snapshot'])
    same([x['label'] for x in opt.r['commands']],expected,'complete independently reconstructed157 order')
    need(opt.r['status']=='passed-optimized-pattern-scope-product-correspondence' and opt.r['failures']==[] and
         opt.r['remaining_outputs']==[] and opt.r['observations']==[] and opt.r['cleanup']==[],'optimized completion/final cleanup')
    same([opt.r[k] for k in ('completed_actors','validated_actors')],[157,157],'optimized final validated totals')
    same([len(opt.r[k]) for k in ('Source_mode_markers','product_correspondence','snapshot_correspondence','C_correspondence')],
         [59,28,36,26],'optimized full product/mode inventories')
    same(opt.r['normal_prerequisite']['externally_selected_report_blob'],NORMAL_BLOB,'optimized original prerequisite binding')
    for marker in opt.r['Source_mode_markers']:
        v=c.rt.decode(opt.read(opt.path(marker['evidence'])).decode());same(v,opt.restore(marker['actual']),'actual mode sidecar bytes')
        need(type(v['optimization']) is int and v['optimization']==v['expected']==1 and v['compiler_modules_loaded']==[],'actual optimized Source mode')
    # Every Source reply remains equal to the independently audited old reply;
    # actual optimized mode is a separate preimport record, never an API rewrite.
    for label,new in oc.items():
        if '--_source' not in new['argv']:continue
        old=next(x for x in normal.commands if x['label']==label)
        for key in ('stdout','stderr'):
            left=opt.data(new[key]);right=n.normal_read(old[key]['path'])
            same(c.rt.decode(left.decode()) if left else None,c.rt.decode(right.decode()) if right else None,'complete optimized Source reply')
        same(new['returncode'],old['returncode'],'optimized Source outcome')
    emitted=[old for old in normal.commands if '--_source' in old['argv'] and 'emit' in old['argv']]
    for old in emitted:
        new=oc[old['label']];oldcore=old['argv'][old['argv'].index('--output')+1];fresh=new['argv'][new['argv'].index('--output')+1]
        previous=n.normal_read(oldcore).decode();fresh_path=Path(str(fresh).replace('$RUN_ROOT',str(opt.original)).replace('$VIVE_ROOT',str(ROOT)))
        # Provider roots are deliberately reused by the157 producer.
        provider=new['argv'][new['argv'].index('--_source')+3]
        provider=str(provider).replace('$VIVE_ROOT',str(ROOT)).replace('$RUN_ROOT',str(opt.original))
        old_physical=Path(opt.r['normal_prerequisite']['selected_root'].replace('$VIVE_ROOT',str(ROOT)))/oldcore.removeprefix('$RUN_ROOT/')
        projected,_=c.rt.project_imports(previous,str(old_physical),str(fresh_path),provider,provider)
        need(opt.read(opt.path(fresh)).decode()==projected,'complete optimized Core/import correspondence')
        need(opt.read(opt.path(str(fresh).removesuffix('.vive')+'.map.json'))==n.normal_read(oldcore.removesuffix('.vive')+'.map.json'),'complete optimized map')
        label=new['label'].removesuffix('-emit');s=c.rt.decode(opt.data(oc[label+'-snapshot']['stdout']).decode())
        old_snapshot=c.rt.decode(n.normal_read('$RUN_ROOT/snapshots/'+label+'-snapshot.json').decode())
        same(s['interface'],old_snapshot['interface'],'complete optimized interface/ABI metadata')
        old_provider=old['argv'][old['argv'].index('--_source')+3]
        profiles=[name for name,p in normal.providers.items() if p['root']==old_provider]
        need(len(profiles)==1,'exact normal provider correspondence')
        selected=Path(opt.r['normal_prerequisite']['selected_root'].replace('$VIVE_ROOT',str(ROOT)))
        closure=[[str(selected/p.removeprefix('$RUN_ROOT/')),n.normal_read(p).decode()] for p,_ in normal.providers[profiles[0]]['closure']]
        same([s['version'],s['entry'],s['sources']],[1,str(fresh_path),[[str(fresh_path),projected],*closure]],'fresh complete ordered snapshot closure')
        if label.startswith('unit-'):
            raw=opt.data(oc[label+'-export']['stdout']);need(raw==n.normal_read('$RUN_ROOT/'+label+'/generated.c'),'entire optimized C')
    selected=Path(opt.r['normal_prerequisite']['selected_root'].replace('$VIVE_ROOT',str(ROOT)))
    for name,p in normal.providers.items():
        closure=[[str(selected/path.removeprefix('$RUN_ROOT/')),n.normal_read(path).decode()] for path,_ in p['closure']]
        for suffix in ('-snapshot','-final-snapshot'):
            s=c.rt.decode(opt.data(oc['provider-'+name+suffix]['stdout']).decode())
            same(s,dict(version=1,entry=closure[0][0],sources=closure,interface=p['interface']),'complete initial/final provider snapshot')
    need(opt.r['guards'][-1]==dict(phase='final',untracked='full') and len(opt.r['final_Core_ELFs'])==3,'optimized final guards')
    for offered,expected in zip(opt.r['final_Core_ELFs'],c.actual_elfs.values()):
        value=deepcopy(offered);value['path']=value['path'].replace('$VIVE_ROOT',str(ROOT))
        same(value,expected,'optimized gate approved installed Core ELF identity')
    tools=Receipt(c,args.tools_root,args.tools_producer,args.tools_report_blob,'tools');tc=tools.commands(58)
    case=c.rt.decode(c.r.git('show','e149619ea37cfc6aa6833f9e36c02904714ff57c:'+HERE+'normal-tools/cases.json'))
    expected=[]
    for engine in ('interpreted','compiled'):
        for phase in ('before','after'):
            if phase=='after':expected.append(dict(label=engine+'-apply',expected_exit=0))
            expected.extend(dict(label=engine+'-'+phase+'-'+suffix,expected_exit=0) for suffix in
                            ('check','api-False','api-True','context-structured','context-source','context-auto','inspect'))
        expected.extend(dict(label=engine+'-'+suffix,expected_exit=code) for suffix,code in
            [('old-before-token',2),('fresh-plain-inspect',0),('same-function-using-pattern',2),('fresh-unused-inspect',0),
             ('unused-helper-name',2),('source-stale-inspect',0),('source-byte-stale',2),('provider-stale-inspect',0),
             ('provider-context-before',0),('provider-byte-stale',2),('provider-check',0),('provider-api',0),
             ('provider-context-after',0),('provider-refreshed-inspect',0)])
    same(tools.r['outer_actor_plan'],expected,'fixed58 source-derived order/outcomes')
    need(tools.r['status']=='passed-pattern-scope-normal-tools-runtime-not-run' and tools.r['runtime_executed'] is False and
         len(tools.r['checks'])==58 and len(tools.r['final_tools'])==6,'normal tools completion/final guards')
    same(tools.r['final_tools'],tools.r['tools'],'all final CLI/host/Core tool identities')
    for offered,expected in zip(tools.r['final_tools'][:3],c.actual_elfs.values()):
        same(dict(path=offered['path'],bytes=offered['bytes'],blob=offered['blob'],identity=offered['identity'][:6]),
             expected,'normal tools approved installed Core ELF identity')
    same([dict(label=x['label'],expected_exit=x['returncode']) for x in tools.r['commands']],tools.r['outer_actor_plan'],'58 exact registered outcomes')
    need(sum(x['returncode']==2 for x in tools.r['commands'])==10,'ten precise tool refusals')
    applies=0
    for row,check in zip(tools.r['commands'],tools.r['checks']):
        same(row['label'],check['label'],'preservation snapshot association')
        stdout,stderr=tools.data(row['stdout']),tools.data(row['stderr'])
        need(row['returncode'] in (0,2) and (not stderr if row['returncode']==0 else not stdout),'tool return/channel')
        reply=c.rt.decode((stdout if row['returncode']==0 else stderr).decode())
        if row['returncode']==2:need(reply['status']=='rejected' and 'revision' not in reply,'actual refused CLI reply')
        if row['label'] in ('interpreted-apply','compiled-apply'):
            applies+=1;key=row['label'].removesuffix('-apply')+'/main/source.vive'
            same({k:v for k,v in check['before'].items() if k!=key},{k:v for k,v in check['after'].items() if k!=key},'successful body edit changed sibling/provider/inventory')
            same(reply['status'],'applied','actual CLI publication result')
            need(check['before'][key]['identity'][:2]!=check['after'][key]['identity'][:2] and
                 check['before'][key]['identity'][5:]==check['after'][key]['identity'][5:],'atomic edit inode/mode/owner/link preservation')
        else:same(check['before'],check['after'],'nonpublication actor changed workspace/stat8')
        for snapshot in (check['before'],check['after']):
            for value in snapshot.values():
                if 'identity' in value:need(len(value['identity'])==8 and all(type(i) is int for i in value['identity']),'saved stat8 snapshot')
    need(applies==2,'both actual body publications')
    need(tools.root==tools.original,'runtime requires actual original edited pair, not an unqualified restored copy')
    handoff=c.rt.decode(tools.data(tools.r['edited_runtime_handoff']).decode())
    same(handoff['source_revision'],args.tools_producer,'actual edited producing Git revision')
    after=c.r.git('show','e149619ea37cfc6aa6833f9e36c02904714ff57c:'+HERE+'normal-tools/after.vive').encode()
    for key,expected in [('source',after),('provider',c.reader.read_bytes())]:
        info=handoff[key];p=Path(info['path']);need(p.read_bytes()==expected,'actual compiled handoff bytes')
        same(replay_identity(p),info['identity'],'actual compiled handoff stat8');need(stat.S_IMODE(p.stat().st_mode)==0o640,'compiled pair0640')
    same(handoff['behavior_literals'],case['behavior_literals'],'frozen edited literals')
    c.r.data['runtime_prerequisites']=dict(normal_independent_audit=result,optimized_report_blob=args.optimized_report_blob,
        tools_report_blob=args.tools_report_blob,optimized_producer=args.optimized_producer,tools_producer=args.tools_producer,
        scope='Root-selected complete report/producer plus stream/product/preservation recount; not an independent full58 semantic reader')
    return n,handoff


def replay_identity(p):
    s=p.lstat();need(p.resolve()==p and stat.S_ISREG(s.st_mode),'canonical regular dependency')
    return [s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns,s.st_mode,s.st_uid,s.st_nlink]


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('source-revision','optimized-producer','optimized-report-blob','tools-producer','tools-report-blob',
                 'build-approval-git','core-review-git','core-review-blob','lake'):p.add_argument('--'+name,required=True)
    for name in ('normal-root','first-attempt','optimized-root','tools-root','build-report','reader-report','transport-report','artifacts'):
        p.add_argument('--'+name,type=Path,required=True)
    p.add_argument('--cc',default='/usr/sbin/clang');a=p.parse_args()
    need(sys.flags.optimize==1,'invoke70 gate with python -O -B')
    for name in ('source_revision','optimized_producer','optimized_report_blob','tools_producer','tools_report_blob',
                 'build_approval_git','core_review_git','core_review_blob'):
        need(re.fullmatch('[0-9a-f]{40}',getattr(a,name)) is not None,'full externally selected immutable identity: '+name)
    for name in ('normal_root','first_attempt','optimized_root','tools_root','build_report','reader_report','transport_report','artifacts'):
        setattr(a,name,getattr(a,name).absolute())
    need(Path(__file__).resolve()==ROOT/HERE/'followthrough.py','promote/freeze Root driver first')
    replay=load(HERE+'replay.py',a.source_revision,'_followthrough_current_replay')
    need(git('show',a.source_revision+':'+HERE+'replay.py')==
         git('show',REPLAY_PROFILE+':'+HERE+'replay.py'),'unreviewed current Replay body')
    a.core_review_path=replay.CORE_REVIEW_PATH
    same([a.build_approval_git,a.core_review_git,a.core_review_blob],[APPROVAL,REVIEW,REVIEW_BLOB],'fixed current A/B selection')
    same([a.core_review_path,replay.CORE_REVIEW_BLOB],[HERE+'core-intake-refresh.json',REVIEW_BLOB],'fixed current Replay intake path/blob')
    need((replay.BUILD,replay.BUILD_TREE,replay.BUILD_APPROVAL)==(BUILD,TREE,a.build_approval_git),'no oldab2/fallback profile')
    leaf=load(HERE+'followthrough_leaf.py',a.source_revision,'_followthrough_leaf')
    audit=load(HERE+'audit.py',AUDIT,'_followthrough_e2ad_audit')
    class Receiver(replay.Replay):
        def prepare_providers(self):
            self.root=ROOT;self.r.bind(a.source_revision,HERE+'followthrough.py');self.r.bind(a.source_revision,HERE+'followthrough_leaf.py')
            self.plan=actor_plan();self.r.data.update(format='pattern-scope-followthrough/1',planned=dict(actors=70,Reference=10,native=14,ELFs=6),actor_plan=self.plan,
                profile=dict(Reader_only=True,Source_optimization=1,module_modes=['O0','O2'],edited_modes=['O2'],historical_primary_unchanged=True))
            # Prerequisites must complete BEFORE the first registered target.
            self.reader=(self.r.out/'provider-tree'/HERE/'providers/reader.vive')
            offered=self.review['provider_profiles']['reader'];need(len(offered['closure'])==1,'Reader closure only')
            member=offered['closure'][0];text=self.r.protected[ROOT/member['path']]
            need(blob(text.encode())==member['blob'],'approved declaring Reader source')
            self.keep(self.reader,text,'approved-current-Reader')
            self.normal,self.handoff=prerequisites(self,a,audit)
            self.check(self.reader,'initial-Reader-check');value=self.snapshot(self.reader,'initial-Reader-snapshot',[(self.reader,text)])
            raw=(json.dumps(value['interface'],sort_keys=True,ensure_ascii=False,separators=(',',':'))+'\n').encode()
            same([len(raw),blob(raw),hashlib.sha256(raw).hexdigest()],[offered['interface'][k] for k in ('bytes','blob','sha256')],'complete approved Reader interface')
            self.providers={'reader':dict(root=self.reader,closure=[(self.reader,text)],interface=value['interface'],snapshot=self.r.out/'snapshots/initial-Reader-snapshot.json')};self.valid()
        def run(self,label,argv,**kw):
            need(len(self.r.data['commands'])<len(self.plan) and self.plan[len(self.r.data['commands'])]==label,'unregistered70 actor')
            return super().run(label,argv,**kw)
    c=None;failure=None
    try:
        c=Receiver(a);c.preflight();leaf.run_prepared(c,c.normal,c.handoff)
        c.check(c.reader,'final-Reader-check');s=c.snapshot(c.reader,'final-Reader-snapshot',c.providers['reader']['closure'])
        same(s['interface'],c.providers['reader']['interface'],'final full Reader metadata');c.valid()
        for path,expected in c.actual_elfs.items():same(c.r.h['focus'].elf(path),expected,'final approved installed ELF')
        need(len(c.r.data['commands'])==len(c.validated)==70 and all(x['validated'] for x in c.r.data['commands']),'complete70 actors')
        same(audit.audit(a.normal_root,ROOT,a.first_attempt),
             c.r.data['runtime_prerequisites']['normal_independent_audit'],
             'complete historical normal evidence changed during follow-through')
        c.r.guard('final');c.r.data.update(status='completed-targets-pending-final-cleanup',completed_actors=70,validated_actors=70);c.r.save()
    except BaseException as error:
        if c is not None:c.r.fail(error,c.stage)
        failure=error
    finally:
        if c is not None:
            for binary in c.r.owned:
                if binary in c.r.retired:continue
                try:c.r.retire(binary,'outer-finally')
                except BaseException as error:c.r.fail(error,'outer-retirement');failure=failure or error
            c.r.data['remaining_outputs']=[c.r.norm(b) for b in c.r.owned if b.exists() or b.is_symlink()]
            c.r.data['status']='failed-finite-pattern-scope-followthrough' if failure else 'passed-finite-pattern-scope-followthrough';c.r.save()
    if failure is not None:raise failure
    return 0


if __name__=='__main__':raise SystemExit(main())
