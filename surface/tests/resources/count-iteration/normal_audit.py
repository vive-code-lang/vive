"""Audit the retained f2 normal-tools receipt; no Source/Core/native commands.

Physical artifacts must accompany --report. --origin-root is the original
canonical repository path, used ONLY for the existing path-bound edit revision
algorithm; it does not redirect current Git reads or physical artifact checks.
"""
import argparse
from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path
import posixpath
import re
import stat
import subprocess

def repository_root():
    for candidate in Path(__file__).resolve().parents:
        if (candidate/'.git').exists() and (candidate/'surface/vive').is_file():
            return candidate
    raise ValueError('cannot find the current Vive Git checkout')


ROOT = repository_root()
OUT = None
ORIGIN_ROOT = None
SOURCE = 'f2c12d503c467b7f7178a339af557cb8ee3baf28'
CORE = 'a603557438004418a81ffba1eeaae8262180434d'
FREEZE = '79fbadbf632e1690022eac6287197f2a35f58764'
REL = 'surface/tests/resources/count-iteration/'
HELPERS = [REL+'normal_tools.py', REL+'runtime.py', REL+'contract.py', REL+'reference.py',
    'surface/tests/cross_layer/processes.py', 'surface/tools/context.py', 'surface/tools/edit_command.py',
    'surface/tools/resource_edit.py', 'surface/tools/provider_snapshot.py']
DEPS = ['core', 'surface/compiler', 'surface/tools', 'surface/vive', REL.rstrip('/'),
    'surface/tests/results/Reference.lean', 'surface/tests/cross_layer/processes.py']
INITIALIZERS = [p+'/__init__.py' for p in ('surface', 'surface/tests', 'surface/tests/cross_layer',
    'surface/tests/resources', REL.rstrip('/'))]
GUARDED = ['core', 'surface/compiler', 'surface/tools', 'surface/vive', REL.rstrip('/'),
    'surface/tests/results/Reference.lean', 'surface/tests/cross_layer/processes.py', *INITIALIZERS]


def need(value, why):
    if not value: raise ValueError(why)


def same(a, b, why):
    need(json.dumps(a, sort_keys=True) == json.dumps(b, sort_keys=True), why)


def decode(text):
    def fields(rows):
        result = {}
        for k, v in rows:
            need(k not in result, 'duplicate JSON field'); result[k] = v
        return result
    return json.loads(text, object_pairs_hook=fields)


def git(*argv, data=None):
    need(argv[0] in ('show', 'rev-parse', 'diff', 'hash-object'), 'not a read-only Git operation')
    p = subprocess.run(['git', *argv], cwd=ROOT, input=data, capture_output=True, timeout=30)
    need(p.returncode == 0 and not p.stderr, 'Git evidence read failed')
    return p.stdout.decode()


def blob(text):
    return git('hash-object', '--no-filters', '--stdin', data=text.encode()).strip()


def norm(text):
    return text.replace(str(OUT), '$RUN_ROOT').replace(str(ROOT), '$VIVE_ROOT')


def expand(text):
    return text.replace('$RUN_ROOT', str(OUT)).replace('$VIVE_ROOT', str(ROOT))


def tree(root):
    result = {}
    for path in sorted(root.rglob('*')):
        info = path.lstat(); need(path.resolve() == path and not path.is_symlink(), 'symlinked physical artifact')
        if stat.S_ISDIR(info.st_mode): result[path.relative_to(root).as_posix()] = dict(kind='directory', mode=oct(stat.S_IMODE(info.st_mode)))
        else:
            need(stat.S_ISREG(info.st_mode) and info.st_nlink == 1, 'nonregular/hardlinked physical artifact')
            result[path.relative_to(root).as_posix()] = dict(kind='file', mode=oct(stat.S_IMODE(info.st_mode)), text=path.read_text())
    return result


def context(value, case, source, entry, edited, mode):
    same([value[k] for k in ('profile', 'validation', 'module', 'entry')],
        ['scalar-0', 'surface-check-passed', 'retained_reader_loops', entry], 'context checked scope')
    same(value['revision'], blob(source), 'context Source-only Git revision')
    same(value['boundaries'], case['context_boundary'], 'context trust boundary')
    if mode == 'source':
        same([value['format'], value['files']], ['source', {'source.vive': source}], 'whole Source context bytes')
        return
    key = 'run' if entry == 'run' else 'scan_after' if edited else 'scan_before'
    same(sorted(value['functions']), case['context_functions'][key], 'context function set')
    same(value['resources'], dict(Reader=dict(trap_finalizer='close_reader')), 'context finalizer contract')
    same(value['callers'], case['context_callers'][entry], 'context callers')
    same(value['omitted_functions'], 9-len(case['context_functions'][key]), 'context omissions')
    same(value['domains'], {n:b for n,b in case['domains'].items() if n!='Small' or key=='scan_before'}, 'context domains')
    same(value['sums'], dict(Report=case['report_variants']) if entry=='run' else {}, 'context outcomes')
    for name, record in value['functions'].items():
        for field, answer in case['signatures'][name].items(): same(record[field], answer, 'context signature')
        body = (case['run_body'] if entry=='run' else case['body_after'] if edited else case['body_before']) if name==entry else (
            'Core binding' if name in ('open_reader','read_reader','close_reader') else 'omitted; use --expand '+name)
        same(record['body'], body, 'context requested/omitted body')
        if name==entry: same(record['calls'], case['context_calls'][key], 'context direct calls')


def main(argv=None):
    global OUT, ORIGIN_ROOT
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--report', type=Path, required=True,
        help='raw retained report beside its complete physical artifact/work tree')
    parser.add_argument('--origin-root', required=True,
        help='original canonical POSIX repository path used in provider-bound revisions; need not exist here')
    args=parser.parse_args(argv)
    report=args.report.absolute()
    need(report.resolve()==report and report.is_file() and not report.is_symlink(), 'report must be a canonical regular file')
    OUT=report.parent
    ORIGIN_ROOT=args.origin_root
    need(ORIGIN_ROOT.startswith('/') and posixpath.normpath(ORIGIN_ROOT)==ORIGIN_ROOT,
         'origin-root must be the original canonical absolute POSIX path')
    d = decode(report.read_text())  # Single retained-report load.
    need(type(d['artifacts_relative']) is str and not d['artifacts_relative'].startswith('/') and
         posixpath.normpath(d['artifacts_relative'])==d['artifacts_relative'] and
         '..' not in Path(d['artifacts_relative']).parts, 'noncanonical retained artifact origin')
    same([d['status'],d['source_revision'],d['core_tools_built_from']],
        ['passed-informed-normal-R1-tools-and-Ok7-client',SOURCE,CORE], 'campaign pin/status')
    need(not d['failures'] and d['first_failure'] is None and not d['remaining_outputs'], 'failed receipt')
    same(git('diff', CORE, SOURCE, '--', 'core'), '', 'Core build/source mismatch')
    case_text = git('show', FREEZE+':'+REL+'normal-tools/case.json'); c=decode(case_text)
    same(d['case_object'], dict(path=REL+'normal-tools/case.json', revision=FREEZE,
        blob=git('rev-parse', FREEZE+':'+REL+'normal-tools/case.json').strip(), text=case_text), 'frozen case')
    same(sorted(d['helper_objects']), sorted(HELPERS), 'helper inventory')
    for path in HELPERS:
        same(d['helper_objects'][path],git('rev-parse',SOURCE+':'+path).strip(),'helper Git blob')
        need(bool(git('show',SOURCE+':'+path)), 'historical helper source object is missing')
    same(sorted(d['source_objects']),sorted(DEPS),'dependency inventory')
    for path in DEPS: same(d['source_objects'][path],git('rev-parse',SOURCE+':'+path).strip(),'dependency object')
    s0=git('show',c['base_revision']+':'+c['source_path']); p0=git('show',c['base_revision']+':'+c['provider_path'])
    same(d['frozen_inputs'],[dict(path=c[key],revision=c['base_revision'],
        blob=git('rev-parse',c['base_revision']+':'+c[key]).strip(),text=text)
        for key,text in [('source_path',s0),('provider_path',p0)]],'frozen Source/provider inputs')
    need(s0.count(c['body_before'])==1,'body replacement ambiguity'); s1=s0.replace(c['body_before'],c['body_after'],1)
    workspace={'source.vive':dict(kind='file',mode='0o640',text=s0), 'provider.vive':dict(kind='file',mode='0o644',text=p0)}
    for name,text in [('good',c['body_after']),('stale',c['body_stale']),*[(r['id'],r['body']) for r in c['bad_bodies']]]:
        workspace[name+'.txt']=dict(kind='file',mode='0o644',text=text)
    same(d['initial_workspace'],workspace,'initial workspace literal bytes/modes')
    same(tree(OUT/'work'),workspace,'final workspace restored exactly')
    need(stat.S_IMODE((OUT/'work').stat().st_mode)==0o700,'work root mode')
    files={r['path']:r for r in d['files']}; need(len(files)==len(d['files'])==23,'file inventory')
    for label,row in files.items():
        path=Path(expand(label)); info=path.lstat()
        need(label.startswith('$RUN_ROOT/') and path.is_relative_to(OUT) and path.resolve()==path
             and stat.S_ISREG(info.st_mode) and stat.S_IMODE(info.st_mode)==0o644,'physical file kind/mode')
        same(path.read_text(),expand(row['text']),'retained physical file bytes')
    commands=d['commands']; need(len(commands)==160 and len({r['label'] for r in commands})==160,'command count/uniqueness')
    bylabel={r['label']:r for r in commands}; events=[]; source,provider=s0,p0; mutation_index=0; editor_index=0
    counts=dict(Reference=0,native=0,builds=0,contexts=0,APIs=0,stale=0,unsafe=0,unsupported=0)
    def provider_revision(text):
        path=posixpath.join(ORIGIN_ROOT,d['artifacts_relative'],'work/provider.vive')
        manifest=json.dumps(dict(entry=path,sources=[[path,text]]),sort_keys=True,separators=(',',':'),ensure_ascii=False).encode()
        return git('hash-object','--no-filters','--stdin',data=b'vive-core-provider-source-v1\0'+manifest).strip()
    def combined(st,pt):
        manifest=json.dumps([blob(st),provider_revision(pt)],separators=(',',':')).encode()
        return git('hash-object','--no-filters','--stdin',data=b'vive-provider-bound-edit-v1\0'+manifest).strip()
    def cmd(label,code=0):
        events.extend(['before:'+label,'after:'+label]); row=bylabel[label]
        need(row['outcome']=='completed' and type(row['returncode']) is int and row['returncode']==code,'actual exit/status')
        need(type(row['stdout']) is str and type(row['stderr']) is str and not row['stderr' if code==0 else 'stdout'],'actual streams')
        same(row['timeout'],300,'timeout'); same(row['launcher_argv'],[d['tools']['python'],'$VIVE_ROOT/'+REL+'normal_tools.py','--_exec',*row['argv']],'actual exec launcher')
        need(row['cwd'] in ('$VIVE_ROOT','$VIVE_ROOT/core'),'unexpected cwd')
        if '--core-query' in row['argv']: same(row['argv'][row['argv'].index('--core-query')+1],label.split('-')[0],'declaration query engine')
        return decode(row['stdout'] if code==0 else row['stderr'])
    def raw(label,code=0):
        # Temporarily use cmd's common checks without treating raw C/admission text as JSON.
        events.extend(['before:'+label,'after:'+label]);row=bylabel[label]
        need(row['outcome']=='completed' and row['returncode']==code and not row['stderr' if code==0 else 'stdout'],'raw actor status/stream')
        same(row['launcher_argv'],[d['tools']['python'],'$VIVE_ROOT/'+REL+'normal_tools.py','--_exec',*row['argv']],'raw launcher')
        same(row['timeout'],300,'raw timeout')
        return row['stdout'] if code==0 else row['stderr']
    def edit(label,code=0,after_source=None):
        nonlocal editor_index,source
        before=deepcopy(workspace); before['source.vive']['text']=source; before['provider.vive']['text']=provider
        engine=label.split('-')[0]
        options=['--core-library','$RUN_ROOT/work/provider.vive','--core-query',engine,'--lake',d['tools']['lake']]
        is_apply=('--expect' in bylabel[label]['argv'])
        expected_argv=[d['tools']['python'],'$VIVE_ROOT/surface/vive','edit','apply' if is_apply else 'inspect',
            '$RUN_ROOT/work/source.vive','--entry','scan']
        if is_apply:
            if label.endswith('apply-Ok7'):token,body=combined(s0,p0),'good'
            elif label.endswith('stale-pre-edit-token'):token,body=combined(s0,p0),'stale'
            elif label.endswith(('stale-Source','stale-provider')):token,body=combined(s1,p0),'stale'
            else:token,body=combined(s0,p0),label[len(engine)+1:]
            expected_argv+=['--expect',token,'--body-file','$RUN_ROOT/work/'+body+'.txt']
        same(bylabel[label]['argv'],expected_argv+options,'exact normal editor argv/token/body file')
        value=cmd(label,code); record=d['editor_snapshots'][editor_index];editor_index+=1
        same(record['label'],label,'editor snapshot order');same(record['before'],before,'editor before tree')
        if after_source is not None: source=after_source
        before['source.vive']['text']=source;same(record['after'],before,'editor after tree')
        if after_source is None:same(record['source_identity_before'],record['source_identity_after'],'read/refusal changed Source identity')
        for identity in (record['source_identity_before'],record['source_identity_after']):
            need(identity[4]==1 and identity[5]==0o640,'Source hardlink/mode')
        return value
    def inspect(label,body):
        value=edit(label);same([value['entry'],value['body'],value['validation']],['scan',body,'surface-check-passed'],'inspect body/validation')
        for k,v in c['inspect_boundary'].items():same(value[k],v,'inspect boundary')
        same([value['revision'],value['provider_revision']],[combined(source,provider),provider_revision(provider)],'independent combined/provider Git identities')
        return value
    def api(prefix):
        result={}
        for entry in ('full','run'):
            value=cmd(prefix+'-'+entry);answer={k:v for k,v in value.items() if k!='fingerprint'}
            signature={k:c['signatures']['run'][k] for k in ('parameters','result')}
            same(answer,dict(profile='scalar-0',module='retained_reader_loops',
                domains={n:b for n,b in c['domains'].items() if entry=='full' or n not in ('Done','Small')},
                functions={n:signature for n in (('run','early') if entry=='full' else ('run',))},sums=dict(Report=c['report_variants'])),'full/selected API contract')
            same(value['fingerprint'],hashlib.sha256(json.dumps(answer,sort_keys=True,separators=(',',':')).encode()).hexdigest(),'API fingerprint')
            result[entry]=value;counts['APIs']+=1
        return result
    def contexts(prefix,edited):
        result={}
        for entry in ('run','scan'):
            values={mode:cmd(prefix+'-'+entry+'-'+mode) for mode in ('structured','source','auto')}
            for mode in ('structured','source'):context(values[mode],c,source,entry,edited,mode)
            size=lambda v:len(json.dumps(v,separators=(',',':'),ensure_ascii=False).encode())
            same(values['auto'],values['source'] if size(values['source'])<size(values['structured']) else values['structured'],'auto context selection')
            result[entry]=values;counts['contexts']+=3
        return result
    snapshots={}
    def snap(prefix,path):
        need(raw(prefix+'-check').startswith('checked '),'missing actual Core admission')
        v=cmd(prefix+'-snapshot');same(v['entry'],path,'snapshot entry');need(type(v['version']) is int and v['version']==1,'snapshot version')
        for name,text in v['sources']:
            expected=provider if name=='$RUN_ROOT/work/provider.vive' else files[name]['text']
            same(text,expected,'complete checked snapshot source')
        snapshots[prefix]=v;return v
    def mutate(label,key,text):
        nonlocal mutation_index,source,provider
        events.extend(['before-mutation:'+label,'after-mutation:'+label]);record=d['mutations'][mutation_index];mutation_index+=1
        before=deepcopy(workspace);before['source.vive']['text']=source;before['provider.vive']['text']=provider
        same([record['label'],record['path'],record['before']],[label,'$RUN_ROOT/work/'+key,before],'controlled mutation before')
        if key=='source.vive':source=text
        else:provider=text
        before[key]['text']=text;same(record['after'],before,'controlled mutation after')
    cleanup_expected=[]
    for engine in ('interpreted','compiled'):
        p=engine+'-';before=inspect(p+'inspect-before',c['body_before']);baseline_api=api(p+'api-before');before_context=contexts(p+'context-before',False)
        provider_before=snap(p+'provider-before','$RUN_ROOT/work/provider.vive')
        for bad in c['bad_bodies']:
            value=edit(p+bad['id'],2);same([value['status'],value['diagnostic']['code']],['rejected',bad['diagnostic']],'unsafe edit refusal')
            same(inspect(p+bad['id']+'-inspect',c['body_before']),before,'unsafe edit invalidated old token');counts['unsafe']+=1
        applied=edit(p+'apply-Ok7',after_source=s1)
        same([applied[k] for k in ('status','validation','durability')],['applied','surface-check-passed','fsync-completed'],'actual durable publication response')
        same([applied['revision'],applied['provider_revision']],[combined(source,provider),provider_revision(provider)],'applied revisions')
        inspect(p+'inspect-Ok7',c['body_after']);same(api(p+'api-Ok7'),baseline_api,'private body API stability');after_context=contexts(p+'context-Ok7',True)
        same(files['$RUN_ROOT/runtime/'+engine+'/source.vive']['text'],s1,'runtime edited Source snapshot')
        scripted=snap(engine+'-script','$RUN_ROOT/runtime/'+engine+'/script-provider.vive');same(scripted['interface'],provider_before['interface'],'script public provider facts')
        for style in ('inline','shared'):
            label=p+style;unit='$RUN_ROOT/runtime/'+engine+'/'+style
            same(raw(label+'-emit'),'','Source emission stdout');client=snap(label+'-client',unit+'/generated.vive')
            projected=snap(label+'-projection',unit+'/reference.vive');same(projected['interface'],client['interface'],'projected checked ABI')
            proc=[v for v in client['interface']['procedures'] if v['name']=='surface_export'];need(len(proc)==1,'unique callable')
            same([proc[0][k] for k in ('params','keyParams','orderParams')],[[],[],[]],'nongeneric callable')
            need(len(proc[0]['formals'])==6,'callable arity')
            for i,formal in enumerate(proc[0]['formals']):
                same([formal[k] for k in ('ty','entry','ok','err')],[dict(kind='word'),True,True,True] if i<3 else [dict(kind='word'),False,True,False],'word ABI occupancy')
                marker=formal.get('valueInput');need(marker is True if i<3 and style=='inline' else marker is None or marker is False,'style-specific val marker')
                need(all(formal.get(key) is None for key in ('loanFrom','loanFromAny','pairedFrom')),'unexpected word ABI loan')
            same(cmd(label+'-Reference'),c['runtime']['expected_Reference'],'literal Reference Ok7');counts['Reference']+=1
            for suffix in ('missing','wrong'):need('requires host trust' in raw(label+'-'+suffix+'-grant',1),'grant refusal')
            text=raw(label+'-C-export');same(text,files[unit+'/generated.c']['text'],'actual C producer stream')
            params=re.findall(r'\bbool\s+vive_loop\s*\(([^()]*)\)\s*\{',text);need(len(params)==1 and len(params[0].split(','))==6,'actual C ABI')
            for i,parameter in enumerate(params[0].split(',')):
                parameter=re.sub(r'\b(?:restrict|__restrict|__restrict__)\b','',parameter).strip()
                need(re.fullmatch(r'uint64_t\s+[A-Za-z_]\w*' if i<3 else r'uint64_t\s*\*\s*[A-Za-z_]\w*',parameter) is not None,'actual uint64 inputs/writable C outputs')
            for mode,flags in [('O0',['-O0']),('O2',['-O2']),('sanitized',['-O1','-g','-fsanitize=address,undefined','-fno-omit-frame-pointer'])]:
                binary=unit+'/'+mode+'.bin';build=bylabel[label+'-'+mode+'-build']
                same(build['argv'],[d['tools']['cc'],'-std=c11',*flags,'-DVIVE_OBSERVER_REPORT','-I','$VIVE_ROOT/core/runtime',unit+'/generated.c','$RUN_ROOT/observer.c','-o',binary],'actual C compile arguments')
                same(raw(label+'-'+mode+'-build'),'','build stdout');counts['builds']+=1
                native_label=label+'-'+mode+'-native';same(cmd(native_label),c['runtime']['expected_native'],'literal full native Ok7');counts['native']+=1
                same(bylabel[native_label]['argv'],[binary,*map(str,[3,0,0,0,0,0,0,0,0,3,2,3,5])],'exact native transport inputs')
                cleanup_expected.append((binary,native_label))
        for label,token in [('stale-pre-edit-token',before['revision'])]:
            value=edit(p+label,2);same([value['status'],value['code']],['rejected','E_STALE'],'old token refusal');counts['stale']+=1
        mutate(p+'outside-body-comment','source.vive',s1+c['source_comment']);value=edit(p+'stale-Source',2);same(value['code'],'E_STALE','Source stale');counts['stale']+=1
        inspect(p+'inspect-commented-Source',c['body_after']);same(api(p+'api-commented-Source'),baseline_api,'Source comment API')
        mutate(p+'restore-Ok7-Source','source.vive',s1);mutate(p+'provider-comment','provider.vive',p0+c['provider_comment'])
        value=edit(p+'stale-provider',2);same(value['code'],'E_STALE','provider stale');counts['stale']+=1
        inspect(p+'inspect-commented-provider',c['body_after']);commented=snap(p+'provider-commented','$RUN_ROOT/work/provider.vive')
        same(commented['interface'],provider_before['interface'],'provider comment schema');need(commented['sources']!=provider_before['sources'],'provider comment source evidence')
        same(api(p+'api-commented-provider'),baseline_api,'provider comment API');same(contexts(p+'context-commented-provider',True),after_context,'provider comment must not alter Source-only context')
        mutate(p+'restore-provider','provider.vive',p0)
        for unsupported in c['unsupported']:
            value=cmd(p+unsupported['id'],2);same([value['status'],value.get('code',value.get('diagnostic',{}).get('code'))],['rejected',unsupported['diagnostic']],'unsupported profile refusal');counts['unsupported']+=1
        mutate(p+'restore-original-Source','source.vive',s0);same(inspect(p+'inspect-restored',c['body_before']),before,'restoration token identity')
    same([row['label'] for row in commands],[phase[7:] for phase in events if phase.startswith('before:')],'160 ordered command labels')
    same([g['phase'] for g in d['guards']],['initial',*events,'final'],'all command/mutation guard phases')
    need(len(d['guards'])==342 and len(d['git_commands'])==718 and mutation_index==10 and editor_index==26,'workflow/Git coverage')
    need(all(row['outcome']=='completed' and row['returncode']==0 and not row['stderr'] for row in d['git_commands']),'failed Git prerequisite')
    for guard in d['guards']:
        need(guard['last']==guard['first']+2,'guard Git span')
        for index,(argv,stdout) in enumerate([(['git','rev-parse','HEAD'],SOURCE+'\n'),(['git','status','--porcelain','--',*GUARDED],'')],guard['first']):
            same(d['git_commands'][index],dict(argv=argv,cwd='$VIVE_ROOT',timeout=30,outcome='completed',returncode=0,stdout=stdout,stderr=''),'actual raw source/dependency guard')
    need(len(d['cleanup'])==12,'cleanup count')
    same([(r['path'],r['after']) for r in d['cleanup']],cleanup_expected,'last-consumer cleanup labels')
    for row in d['cleanup']:
        need(row['removed'] is True and row['absent'] is True and not row['consumers'] and row['bytes']>0 and row['allocated_bytes']>0,'retirement safety')
        path=Path(expand(row['path']));need(not path.exists() and not path.is_symlink(),'native output remains')
    same(d['recovered_allocated_bytes'],sum(r['allocated_bytes'] for r in d['cleanup']),'allocated cleanup accounting')
    need(not any(path.name.startswith('.edit') for path in OUT.rglob('*')),'editor temporary residue')
    actual_files={path.relative_to(OUT).as_posix() for path in OUT.rglob('*') if path.is_file()}
    expected_files={label.removeprefix('$RUN_ROOT/') for label in files}|{'work/'+name for name in workspace}|{report.name}
    same(sorted(actual_files),sorted(expected_files),'complete physical tree/forbidden-output absence')
    print(json.dumps(dict(status='independent-normal-tools-audit-complete',source=SOURCE,Core=CORE,fixture=FREEZE,
        commands=160,Git_operations=718,guards=342,physical_retained_files=23,workspace_files=len(workspace),total_physical_files=len(actual_files),
        editor_snapshots=26,controlled_mutations=10,counts=counts,retirements=12,
        recovered_bytes=sum(r['bytes'] for r in d['cleanup']),recovered_allocated_bytes=d['recovered_allocated_bytes'],
        trust_limits='Finite normal CLI checked-default and informed Ok7 examples; no direct internal API parity, new recheck mode, concurrent-editor/atomicity proof or performance/token claim. Provider-bound revision recomputation requires the explicit original canonical origin-root; labels alone do not supply it.')))


if __name__=='__main__':main()
