"""Offline downloaded receipt-reader audit; no receiver imports or execution."""
import argparse
from copy import deepcopy
import hashlib
import json
from pathlib import Path, PurePosixPath
import re

F='07353f6a435d7b3b212a5e0edba45b09fb505722'
V='61e26a79b6431c991cddf52cd4b94e9f5c8edc7c'
T='78b8c4bbc382076192ece70ed05eee82a83a81ec'
N='4dbeef4ffe4990f2179bae07af820f1d0b80f5a7'
U='60c3e01ac769da3954491476342967690e44e207'
O='3d2b8a12de0264181356a9303d0a18521e992282'
E='377d3ef2323fa862a1dca3fd47aaedca22d11489'
TREES={N:'955fd99ea2d466a34622dc880a7e3a4b763fed2c',U:'7e42b1a90cdd9a3f73c11b0c398b03563b9d1866',
       O:'45bf302aeb5d2f715835d2740ada07d42b5979db',E:'f0c0dc2d2e97e970ef60ec7cf063e5492549eeaa'}
HERE='surface/tests/collections/counted/'
PROFILES=('O0','O2','sanitized')
OBSERVER='31e72c22b7bc07acd89eeb94f4cfa1252c05d97b'
REFERENCE='feb0219f49073015a38a17113385f517eb8a93a1'


def need(value,message):
    if not value:raise ValueError(message)


def canon(value):return json.dumps(value,sort_keys=True,separators=(',',':'),ensure_ascii=False,allow_nan=False).encode()
def blob(raw):return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
def same(a,b,message):
    if type(a) is bytes or type(b) is bytes:need(type(a) is bytes and type(b) is bytes and a==b,message)
    else:need(canon(a)==canon(b),message)
def read(path):return json.loads(path.read_bytes())
def member(root,name):
    relative=PurePosixPath(name);need(not relative.is_absolute() and '..' not in relative.parts,'unsafe receipt member')
    path=root/str(relative);need(path.is_file() and not path.is_symlink() and path.resolve().is_relative_to(root.resolve()),'missing/nonregular receipt: '+str(path));return path
def option(argv,key):return argv[argv.index(key)+1]
def keep(value,keys):return {k:deepcopy(value[k]) for k in keys}
def lines(text):return [json.loads(line) for line in text.splitlines()]


def fixture(data,revision,path,expected_blob):
    raw=member(data,'fixtures/'+revision+'/'+path).read_bytes();same(blob(raw),expected_blob,'frozen Git fixture differs: '+path);return raw


class Run:
    def __init__(self,data,role,mode,pin,status):
        self.root=data/(role+'-'+mode);self.r=read(member(self.root,'report.json'));self.role=role;self.mode=mode
        same((self.r['status'],self.r['source_revision'],self.r['core_tools_built_from'],self.r['first_failure']),
             (status,pin,N,None),'wrong completed run/source/build: '+str(self.root))
        if 'source_tree' in self.r:same(self.r['source_tree'],TREES[pin],'wrong producing tree')
        if 'python_optimize' in self.r:same(self.r['python_optimize'],int(mode=='optimized'),'wrong producer Python mode')
        build_path='build.json' if role=='admission' else 'prerequisites/actual-Core-build.json'
        build=read(member(self.root,build_path));same((build['status'],build['revision'],build['core_tree'],build['exit_code']),
            ('passed',N,'de649e8b1aca8aed3fb56dd483750838c222d7fa',0),'wrong actual Core receipt')
        same(build['command'][1:],['build','vive','declarations','nativeC'],'wrong built targets')
        need(PurePosixPath(build['cwd']).name=='core','wrong build cwd');self.checkout=PurePosixPath(build['cwd']).parent
        self.commands={};self.raw={}
        for i,row in enumerate(self.r['commands']):
            label=row['id'] if role=='admission' else row['label'];need(label not in self.commands,'duplicate actor')
            same(row.get('state',row.get('outcome')),'completed','actor not completed')
            need(type(row['expected_exit']) is int and row['expected_exit'] in (0,2),'invalid expected exit type')
            negative=(role=='admission' and re.match(r'^R0[1-9]-',label)) or (role=='tools' and any(label.endswith('-'+s) for s in ('old-while-revision','immutable-index','consume-before-continue','source-stale','provider-source-stale')))
            same(row['expected_exit'],2 if negative else 0,'false successful/refused actor category')
            same(row.get('exit_code',row.get('returncode')),row['expected_exit'],'actor exit mismatch')
            need(type(row['argv']) is list and all(type(x) is str for x in row['argv']),'bad recorded argv')
            if role=='admission':stdout,stderr=row['stdout'],row['stderr']
            else:
                directory='commands/'+str(i).zfill(3 if role=='tools' else 4)+'-'+label
                if role=='tools':same(row['directory'],directory,'wrong stream directory')
                stdout=member(self.root,directory+'/stdout.txt').read_text();stderr=member(self.root,directory+'/stderr.txt').read_text()
                self.raw[label]=directory
            need(not (stderr if row['expected_exit']==0 else stdout),'wrong stream/channel: '+label)
            need('Traceback (most recent call last)' not in stderr,'traceback presented as refusal')
            self.commands[label]=(row,stdout,stderr)
        paths=[];self.source_objects=set()
        for item in self.r.get('files',[]):
            raw=member(self.root,item['path']).read_bytes();same((len(raw),blob(raw)),(item['bytes'],item['blob']),'retained input/export changed');paths.append(item['path']);self.source_objects.add(blob(raw))
        same(len(paths),len(set(paths)),'duplicate retained-file inventory')
        for row in self.r.get('git_commands',[]):
            same((row['outcome'],row['returncode'],row['stderr']),('completed',0,''),'recorded source guard failed')
            if row['argv'][1]=='show':self.source_objects.add(blob(row['stdout'].encode()))
        for folder in ('inputs','work'):
            for p in (self.root/folder).rglob('*.vive'):
                raw=member(self.root,p.relative_to(self.root).as_posix()).read_bytes();self.source_objects.add(blob(raw))
    def plan(self,labels):same(list(self.commands),labels,'missing/reordered/extra actor inventory')
    def value(self,label):
        row,out,err=self.commands[label];return json.loads(out if row['expected_exit']==0 else err)
    def stream(self,label):return self.commands[label][1]
    def argv(self,label):return self.commands[label][0]['argv']
    def refusal(self,label,code):
        row,out,err=self.commands[label];same(row['expected_exit'],2,'refusal not expected');value=json.loads(err)
        same(value['status'],'rejected','tool error is not refusal')
        same(value.get('code',value.get('diagnostic',{}).get('code')),code,'wrong independent refusal code')
        need(not {'facts','dependencies','revision'}.intersection(value),'refusal advertises successful payload')
        if code=='E_STALE':same(sorted(value),['code','message','status'],'stale refusal shape changed');need(type(value['message']) is str,'stale message missing')
        else:
            same(sorted(value),['diagnostic','status'],'semantic refusal shape changed');diagnostic=value['diagnostic']
            need({'code','message','line','column'}<=set(diagnostic)<={'code','message','line','column','source'},'Diagnostic.record fields changed')
            need(type(diagnostic['message']) is str and all(type(diagnostic[k]) is int and diagnostic[k]>0 for k in ('line','column')),'missing typed diagnostic location/message')
    def snapshot(self,label):
        value=self.value(label);same(sorted(value),['entry','interface','sources','version'],'incomplete full snapshot')
        same((value['version'],value['entry']),(1,self.argv(label)[-1]),'wrong snapshot root')
        need(type(value['interface']) is dict and type(value['sources']) is list and value['sources'],'invalid snapshot')
        names=[r[0] for r in value['sources']];same(names[0],value['entry'],'closure root not first');same(len(names),len(set(names)),'duplicate closure member')
        for name,text in value['sources']:need(blob(text.encode()) in self.source_objects,'snapshot source missing from retained source objects')
        return value


def expected_api(case,selected):
    lit=case['api_literal'];value=keep(lit,('profile','module','functions','sums'))
    value['domains']={k:v for k,v in lit['full_domains'].items() if not selected or k in lit['selected_domain_keys']}
    return dict(value,fingerprint=hashlib.sha256(canon(value)).hexdigest())


def run_body(raw):
    tail=raw.decode().split('pub run(',1)[1];return tail[tail.index('{'):-1]


def edited_source(candidate,row,accepted):
    text=candidate.decode();changes=accepted[row['same_edits_as']].get('edits',[]) if 'same_edits_as' in row else row.get('edits',[])
    for edit in changes:
        count=edit.get('occurrences',1);same(text.count(edit['old']),count,'frozen additive edit no longer exact');text=text.replace(edit['old'],edit['new'],count)
    if 'helper_before_run' in row:text=text.replace('pub run(',row['helper_before_run']+'pub run(',1)
    return text.encode()


def expected_reference(row):return keep(row['expected'],('status','words','allocation_attempts'))|dict(elements_held=0,fault=None)


def runtime(data,mode,packet,original,case,candidate,while_raw,edited=False):
    run=Run(data,'edited' if edited else 'runtime',mode,E if edited else N if mode=='normal' else O,
        'passed-exact-edited-counted-client-runtime' if edited else 'passed-counted-closed-instance-runtime')
    same(run.r['fixture_revision'],F,'wrong runtime fixture pin');same(run.r['mode'],'edited-exact-client' if edited else 'qualification','wrong runtime mode')
    accepted={r['id']:r for r in packet['accepted']};base=[('edited-client',candidate,[next(c for c in original['cases'] if c['id']=='denied-growth')],False)] if edited else [('while',while_raw,original['cases'],True),('candidate',candidate,original['cases'],True)]
    if not edited:base += [(r['id'],edited_source(candidate,r,accepted),[r],False) for r in packet['accepted']]
    expected_labels=['provider-admit','provider-before','cc-version','lean-version'];jobs=[];controls=[]
    for ident,source,rows,mutate in base:
        expected_labels += [ident+'-check',ident+'-api']
        for style in ('inline','shared'):
            label=ident+'-'+style;jobs.append((label,rows));expected_labels += [label+s for s in ('-emit','-admit','-snapshot','-reference')]
            for profile in PROFILES:expected_labels += [label+'-'+profile+s for s in ('-export','-cc','')]
            if mutate:
                for control,case_id in original['controls'].items():
                    name=label+'-'+control;controls.append((name,label,control,next(r for r in rows if r['id']==case_id)))
                    expected_labels += [name+s for s in ('-admit','-snapshot','-reference','-export','-cc','')]
        check=dict(case['check_literal'],functions=6 if ident=='A06-private-edit-count-worker' else 5)
        same(run.value(ident+'-check'),check,'Source check/authority differs');same(run.value(ident+'-api'),expected_api(case,True),'runtime selected API differs')
        filename='candidate' if ident in ('candidate','edited-client') else ident
        same(member(run.root,'sources/'+filename+'.vive').read_bytes(),source,'runtime Source differs from frozen independent text')
        recorded_out=PurePosixPath(option(run.r['argv'],'--out'))
        if not recorded_out.is_absolute():recorded_out=run.checkout/recorded_out
        actual_source=option(run.r['argv'],'--source-file') if edited else str(recorded_out/'sources'/(filename+'.vive'))
        for action in ('check','api'):
            argv=run.argv(ident+'-'+action);same(argv[argv.index(action)+1],actual_source,'Source tool used another client')
            same(option(argv,'--core-query'),'compiled','runtime Source query was not compiled')
        for style in ('inline','shared'):
            argv=run.argv(ident+'-'+style+'-emit');same(argv[argv.index('emit-core-export')+1],actual_source,'emitter used another Source')
            same(option(argv,'--calls'),style,'wrong emitter strategy')
    expected_labels += ['provider-after'];run.plan(expected_labels)
    same(len(expected_labels),33 if edited else 305,'wrong independent command total')
    same(run.snapshot('provider-before'),run.snapshot('provider-after'),'whole actual provider observation changed')
    same(blob(member(run.root,'Reference.lean').read_bytes()),REFERENCE,'Reference observer source changed')
    same([r['id'] for r in run.r['jobs']],[j[0] for j in jobs],'job inventory differs')
    def executions(label,rows,expected_native,expected_ref):
        ref_label=label+'-reference';ref=lines(run.stream(ref_label));same(ref,expected_ref,'complete raw Reference differs')
        ref_args=run.argv(ref_label);same(ref_args[-len(rows):],[','.join(map(str,r['inputs']))+'/'+str(r.get('deny_allocation',-1)) for r in rows],'Reference inputs/denials differ')
        need('--run' in ref_args and ref_args[ref_args.index('--run')+1].endswith('/Reference.lean'),'wrong Reference runner')
        return ref
    def physical(label,rows,expected):
        directory='native/'+label
        same(blob(member(run.root,directory+'/observer.c').read_bytes()),OBSERVER,'physical Report4 observer/sentinels changed')
        same(member(run.root,directory+'/unit.c').read_bytes(),run.stream(label+'-export').encode(),'C export stream/file differ')
        cc=run.argv(label+'-cc');need('-DNDEBUG' not in cc and '-Werror=incompatible-pointer-types' in cc,'typed/asserting observer compile weakened')
        expected_opt='-O1' if label.endswith('-sanitized') else '-O0' if label.endswith('-O0') else '-O2'
        same([v for v in cc if v in ('-O0','-O1','-O2','-O3','-Os','-Ofast')],[expected_opt],'wrong native optimization profile')
        need(not any(v.startswith('-DNDEBUG') for v in cc),'physical assertions disabled')
        if label.endswith('-sanitized'):
            for flag in ('-fsanitize=address,undefined','-fno-sanitize-recover=all','-fno-omit-frame-pointer'):need(flag in cc,'missing fatal sanitizer flag')
        native=lines(run.stream(label));same(native,expected,'complete physical allocation/value/trap fields differ')
        stdin=''.join(' '.join(map(str,r['inputs']+[r.get('deny_allocation',-1)]))+'\n' for r in rows)
        same(member(run.root,run.raw[label]+'/stdin.txt').read_text(),stdin,'native input/denial stream differs')
        same(run.argv(label),[option(cc,'-o')],'execution did not use just-built observer')
        env=run.commands[label][0]['environment'];need('halt_on_error=1' in env['ASAN_OPTIONS'] and 'halt_on_error=1' in env['UBSAN_OPTIONS'],'fatal sanitizer environment missing')
        return native
    for record,(label,rows) in zip(run.r['jobs'],jobs):
        same(record['cases'],[r['id'] for r in rows],'job case inventory changed');same(sorted(record['native']),sorted(PROFILES),'missing native profile')
        source=member(run.root,'core/'+label+'.vive').read_bytes();snap=run.snapshot(label+'-snapshot');same(snap['sources'][0][1].encode(),source,'checked Core snapshot differs from emitted file')
        need(run.argv(label+'-admit')[-2:] == ['check',run.argv(label+'-snapshot')[-1]],'generated Core not admitted')
        same(option(run.argv(label+'-emit'),'--output'),run.argv(label+'-snapshot')[-1],'snapshot did not use emitted Core')
        ref=executions(label,rows,None,[expected_reference(r) for r in rows]);same(record['reference'],ref,'report/raw Reference differ')
        for profile in PROFILES:same(record['native'][profile],physical(label+'-'+profile,rows,[r['expected'] for r in rows]),'report/raw native differ')
    same([r['id'] for r in run.r['controls']],[c[0] for c in controls],'wrong separate-control inventory')
    for record,(name,parent,mutation,row) in zip(run.r['controls'],controls):
        text=member(run.root,'core/'+parent+'.vive').read_text();op='pop' if mutation=='wrong-pop' else 'push'
        matches=list(re.finditer(r'call vector_'+op+r'<word> (\w+) (\w+) -> (\w+) (\w+)',text));same(len(matches),1,'wrong-Core control site ambiguous')
        owner,item,ok,err=matches[0].groups();branch=ok if op=='pop' else err;target='counted_mutation_done'
        instruction='  set '+item+' 0\n' if op=='pop' else '  call vector_clear<word> '+owner+' -> '+target+' '+target+'\n'+target+':\n'
        changed=member(run.root,'core/'+name+'.vive').read_bytes();same(changed,text.replace(branch+':\n',branch+':\n'+instruction,1).encode(),'real wrong-Core bytes differ')
        same(run.snapshot(name+'-snapshot')['sources'][0][1].encode(),changed,'wrong-Core admission snapshot differs')
        need(run.argv(name+'-admit')[-2:] == ['check',run.argv(name+'-snapshot')[-1]],'wrong Core not actually submitted for admission')
        words=[0,0,0,1] if op=='pop' else [2,0,0,0];ref=executions(name,[row],None,[expected_reference(row)|dict(words=words)])[0]
        native=physical(name,[row],[row['expected']|dict(words=words)])[0]
        same((record['admitted'],record['detected'],record['reference'],record['native']),(True,True,ref,native),'wrong-code summary/raw disagreement')
    same((len(jobs),len(controls),run.r['reference_count'],run.r['native_count']), (2,0,2,6) if edited else (18,8,142,426),'runtime summary count differs')
    same(run.r['remaining_native_outputs'],[],'native outputs still retained')
    same(len(run.r['cleanup']),6 if edited else 62,'incomplete native retirement inventory')
    need(all(r['removed'] is True for r in run.r['cleanup']),'native retirement failed')
    same(run.r['recovered_allocated_bytes'],sum(r['allocated_bytes'] for r in run.r['cleanup']),'cleanup total differs')
    return run


def admission(data,mode,packet,candidate):
    run=Run(data,'admission',mode,N if mode=='normal' else O,'passed-R3-real-provider-admission')
    same(run.r['freeze'],F,'wrong admission fixture');same(run.r['runtime_attempted'],False,'admission became runtime claim')
    labels=['snapshot-'+str(i) for i in range(4)]
    for row in packet['R3_migrations']['cases']:
        labels += [row['id']+'-while',row['id']+'-count'];same(run.value(labels[-2]),run.value(labels[-1]),'migration public API differs')
    labels += [r['id'] for r in packet['refused']]+[packet['admission_controls'][0]['id']];run.plan(labels);same(len(labels),22,'admission actor count differs')
    for i in range(4):run.snapshot('snapshot-'+str(i))
    same(run.r['migrations'],[dict(id=r['id'],status='checked',API_equal=True) for r in packet['R3_migrations']['cases']],'migration summary differs')
    for row in packet['refused']:
        text=row.get('full_source',candidate.decode())
        for edit in row.get('edits',[]):same(text.count(edit['old']),1,'refusal edit ambiguous');text=text.replace(edit['old'],edit['new'],1)
        text += row.get('append_function','');same(member(run.root,row['id']+'/source.vive').read_bytes(),text.encode(),'refused source not frozen neighbor')
        run.refusal(row['id'],row['expected_code'])
        same(member(run.root,row['id']+'/output.vive').read_bytes(),b'prior-Core-product\n','refusal published Core');same(member(run.root,row['id']+'/map.json').read_bytes(),b'prior-map-product\n','refusal published map')
    same(run.r['refusals'],[dict(id=r['id'],code=r['expected_code'],products_unchanged=True) for r in packet['refused']],'refusal summary differs')
    control=packet['admission_controls'][0];seed=next(r for r in packet['refused'] if r['id']==control['source_from']);old,new=control['replace_once']
    same(member(run.root,'fully-explicit-reader.vive').read_text(),seed['full_source'].replace(old,new,1),'positive mixed neighbor differs')
    same(run.value(control['id']),dict(status='checked',profile='scalar-0',functions=3,core_admission='not-run'),'positive explicit neighbor failed')
    return run


def tools(data,mode,case,candidate,while_raw):
    run=Run(data,'tools',mode,U if mode=='normal' else O,'passed-normal-tools-runtime-unrun');same(run.r['packet_revision'],T,'wrong normal-tools packet')
    suffixes=['provider-before','check-before','api-before-full','api-before-run','context-before-structured','context-before-source','context-before-auto','inspect-before','apply-count','check-after','api-after-full','api-after-run','context-after-structured','context-after-source','context-after-auto','inspect-after','old-while-revision','immutable-index','consume-before-continue','source-stale','inspect-restored','provider-comment','check-provider','api-provider-full','api-provider-run','context-provider-structured','context-provider-source','context-provider-auto','provider-source-stale','inspect-provider']
    labels=['provider-original']+[e+'-'+s for e in case['engines'] for s in suffixes]+['provider-final'];run.plan(labels);same(len(labels),62,'wrong tools count')
    same(run.r['target_actor_count'],62,'false tools summary');same(run.r['runtime_executed'],False,'normal tools falsely count runtime');same((run.r['created_native_outputs'],run.r['rust_outputs']),(0,0),'unexpected tools outputs')
    original=run.snapshot('provider-original');same(run.snapshot('provider-final'),original,'shared provider changed')
    def context(raw,body,source_format):
        lit=case['context_literal'];value=keep(lit,('profile','module','entry','validation','boundaries'));value['revision']=blob(raw)
        if source_format:return dict(value,format='source',files={'source.vive':raw.decode()})
        functions=deepcopy(lit['functions']);functions['run']['body']=body
        return dict(value,domains=case['api_literal']['full_domains'],sums=case['api_literal']['sums'],resources=lit['resources'],functions=functions,callers=[],omitted_functions=0)
    def provider_revision(value):return blob(b'vive-core-provider-source-v1\0'+canon(keep(value,('entry','sources'))))
    def revision(raw,provider):return blob(b'vive-provider-bound-edit-v1\0'+canon([blob(raw),provider]))
    same([c['label'] for c in run.r['checks']],labels,'missing workspace-preservation receipt')
    refusals={r['id']:r['expected_code'] for r in case['refusals']}
    for engine in case['engines']:
        prefix=engine+'-';before=run.snapshot(prefix+'provider-before');after=run.snapshot(prefix+'provider-comment');p0=provider_revision(before);p1=provider_revision(after)
        same(after['interface'],before['interface'],'provider-only LF altered interface')
        same(after['sources'],[[n,('\n' if n==before['entry'] else '')+t] for n,t in before['sources']],'provider-only edit changed other closure bytes')
        need(p0!=p1,'provider byte revision did not change')
        for stage,raw,body,p in [('before',while_raw,run_body(while_raw),p0),('after',candidate,run_body(candidate),p0),('provider',candidate,run_body(candidate),p1)]:
            same(run.value(prefix+'check-'+stage),case['check_literal'],'normal check literal differs')
            for selected in (False,True):same(run.value(prefix+'api-'+stage+('-run' if selected else '-full')),expected_api(case,selected),'full normal API/fingerprint differs')
            structured=context(raw,body,False);full=context(raw,body,True)
            for form in ('structured','source','auto'):
                expected=full if form=='source' or (form=='auto' and len(canon(full))<len(canon(structured))) else structured
                same(run.value(prefix+'context-'+stage+'-'+form),expected,'complete context/literal/boundary differs')
        for label,raw,p in [('inspect-before',while_raw,p0),('inspect-after',candidate,p0),('inspect-restored',candidate,p0),('inspect-provider',candidate,p1)]:
            expected=keep(case['edit_literal'],('entry','profile','experiment','revision_scope','core_admission','validation','boundaries'))
            same(run.value(prefix+label),dict(expected,body=run_body(raw),provider_revision=p,revision=revision(raw,p)),'inspect full body/revisions differ')
        expected=keep(case['edit_literal'],('profile','experiment','revision_scope','core_admission','validation','boundaries'))|case['edit_literal']['apply']
        same(run.value(prefix+'apply-count'),dict(expected,provider_revision=p0,revision=revision(candidate,p0)),'successful edit boundary/revision differs')
        for label,code in refusals.items():run.refusal(prefix+label,code)
        same(member(run.root,'work/'+engine+'/source.vive').read_bytes(),candidate,'edited Source is not exact frozen count')
    for check in run.r['checks']:
        if not check['label'].endswith('-apply-count'):same(check['workspace_before'],check['workspace_after'],'tool/refusal changed workspace unexpectedly')
        else:
            engine=check['label'].split('-')[0];key=engine+'/source.vive';before=check['workspace_before'];after=check['workspace_after']
            same({k:v for k,v in before.items() if k!=key},{k:v for k,v in after.items() if k!=key},'edit changed another product/input')
            same((before[key]['blob'],after[key]['blob']),(blob(while_raw),blob(candidate)),'edit publication bytes differ')
            same(before[key]['identity'][-1],after[key]['identity'][-1],'edit changed source mode');need(before[key]['identity'][:2]!=after[key]['identity'][:2],'edit failed to replace source inode')
    same(sum(row['expected_exit']==2 for row in run.r['commands']),10,'wrong normal-tools refusal count')
    same([h['engine'] for h in run.r['handoffs']],case['engines'],'missing engine handoff')
    for h in run.r['handoffs']:same((h['source_blob'],h['case_id'],h['runtime_status']), (blob(candidate),'denied-growth','unrun'),'tool handoff misclassified runtime')
    return run


def audit(data,source_revision):
    """Pure read-only entry for independent copied-data corruption probes."""
    need(re.fullmatch('[0-9a-f]{40}',source_revision) is not None,'full requested audit source revision required')
    data=Path(data);packet=json.loads(fixture(data,F,HERE+'cases.json','bff6fac74e6acd9c09f8f74d8770100938b337fd'))
    original=json.loads(fixture(data,V,'surface/tests/collections/vector/cases.json','aee1028e038f82d0a47c64f5a9559f2e21cc7793'))
    case=json.loads(fixture(data,T,HERE+'normal-tools/case.json','2c74679e1437cd4b70be85630a822c6a0da07c0c'))
    candidate=fixture(data,F,HERE+'candidate.vive','522083767249dc67adabbb625df11613dc0d3fa3')
    while_raw=member(data/'runtime-normal','sources/while.vive').read_bytes();same(blob(while_raw),'1124e1070c8d31e8f88eaeb9b31d37dfccbcf006','historical while fixture differs')
    same([r['id'] for r in original['cases']],packet['original32']['ids'],'original32 inventory changed');same(original['controls'],packet['original32']['wrong_code_controls'],'original wrong-code oracle changed')
    results=[]
    for mode in ('normal','optimized'):
        a=admission(data,mode,packet,candidate);r=runtime(data,mode,packet,original,case,candidate,while_raw)
        t=tools(data,mode,case,candidate,while_raw);e=runtime(data,mode,packet,original,case,candidate,while_raw,True)
        h=t.r['runtime_handoff'];argv=e.r['argv'];same((option(argv,'--source-file'),option(argv,'--provider-file'),option(argv,'--case-id')),(h['source'],h['provider'],'denied-growth'),'edited runtime did not use normal-tools compiled handoff')
        same(e.snapshot('provider-before'),t.snapshot('compiled-provider-comment'),'edited provider closure is not the exact tool handoff')
        results.append(dict(mode=mode,producer_pins={k:x.r['source_revision'] for k,x in [('admission',a),('runtime',r),('tools',t),('edited',e)]},admission_commands=22,primary_commands=305,primary_Reference=142,primary_native=426,separate_wrong_Core_controls=8,tool_commands=62,tool_refusals=10,edited_commands=33,edited_Reference=2,edited_native=6))
    failed=read(member(data,'failed/edited-normal-01/report.json'))
    same((failed['status'],failed['source_revision'],failed['first_failure']['message']),('failed',O,'incomplete emitter/control/runtime inventory'),'first failed edited run was relabelled or changed')
    return dict(status='passed-offline-downloaded-receipt-audit',requested_audit_source_revision=source_revision,runs=results,
        retained_first_failure='Original edited-normal-01 failed its old final inventory after observations; never counted as a passing run.',
        limits='Receipt/stream/literal consistency only, no re-execution or replay. Original32/additive7/edited old denied-growth are separate. Recorded builds/live identities, Source/Core/C compiler/runtime remain trusted; no native refinement, token/performance, public facts basis or general resource claim.')


def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--data',type=Path,required=True);parser.add_argument('--source-revision',required=True);parser.add_argument('--out',type=Path,required=True);args=parser.parse_args()
    need(not args.out.exists(),'use a fresh audit report path')
    try:result=audit(args.data,args.source_revision)
    except BaseException as error:
        args.out.write_text(json.dumps(dict(status='failed-offline-receipt-audit',type=type(error).__name__,message=str(error)),indent=2)+'\n');raise
    args.out.write_text(json.dumps(result,indent=2)+'\n')


if __name__=='__main__':main()
