"""Independent saved-data consistency reader; no recipe/checker/member execution."""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path, PurePosixPath
import stat
import sys

sys.dont_write_bytecode = True
PIN = '80809cbccb07a1f6b4da56c405710d06b3120839'
REV = '6662d48e13eba83d1fddab41db81d57165192dfe'
RECIPE = '7b11298a432227a83a6a804bc00845c4c7dede69'
PREFIX = 'surface/tests/context/scope-origins/captured/'
IDS = ['N06-source-bytes','N07-import-retarget','N09-late-module-loader','N10-late-single-owner']
WORKERS = [(19256,'9758dc771fad17788fb6eacd1cd0cdb157d5be16','40df5d9847f2d86a39e852ae83b87d438ae4c8e2','worker_source_bytes.py',498070),
           (22800,'8889adf55f486bfe8a4fab95a7a723018b033cb7','47a656d1a7f6f5f807fd916c93ddba37c35b45bc','worker_import_retarget.py',501614),
           (16290,'197586c3a4d47df287192f0ac0c7bd2ca5b0a4ba','297b0ccb19ec32a02346f43b2ea721fc112cc207','worker_module_loader.py',495104),
           (16345,'5ff295f5002c89433eb5869daea81341eaa2a3c1','4930c1cb485cd7a698043c581629aa39b7ff1edc','worker_single_owner.py',495159)]
STRICT = ['Boolean-member-count','Boolean-source-bytes','Boolean-member-bytes','changed42-helper',
          'worker-revision-swap','old-contract','changed-query','addressed-member-mismatch',
          'addressed-bootstrap-mismatch',"closed-ID/'unknown'","closed-ID/''",'closed-ID/True',
          'closed-ID/0','closed-ID/{}',"closed-ID/{'variant': 'N06-source-bytes'}",'static-lowering-omission']
GUARDS = dict.fromkeys(('process','encoder','capture','surface_import','member_execution','writes','network','premature_projection'),0)
LIMIT = 'Exact saved data and closed fake Git responses only. No encoding/capture/import of Source, worker or helpers; no query/runtime/N09 known-unapproved-object qualification.'
PASS = b'PASS: original4 positives/15 refusals +1 additive refusal; length-only fault distinguished; guards zero\n'


def need(value, cause):
    if not value: raise ValueError(cause)


def blob(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()


def read(path):
    path = path.absolute()
    need(path.resolve(strict=True)==path,'canonical selected file')
    with os.fdopen(os.open(path,os.O_RDONLY|os.O_CLOEXEC|os.O_NONBLOCK|os.O_NOFOLLOW),'rb') as stream:
        before=os.fstat(stream.fileno()); need(stat.S_ISREG(before.st_mode),'regular selected file')
        raw=stream.read(4*1024*1024+1); after=os.fstat(stream.fileno())
    identity=lambda s:(s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns,s.st_mode)
    need(len(raw)<=4*1024*1024 and identity(before)==identity(after)==identity(path.lstat()),'stable bounded file read')
    return raw,format(stat.S_IMODE(after.st_mode),'04o')


def decode(raw):
    def pairs(rows):
        result={}
        for key,value in rows:
            need(key not in result,'duplicate JSON key'); result[key]=value
        return result
    def number(text):
        value=float(text); need(math.isfinite(value),'nonfinite JSON'); return value
    def refuse(text): raise ValueError('nonfinite JSON')
    return json.loads(raw,object_pairs_hook=pairs,parse_float=number,parse_constant=refuse)


def same(left,right,cause):
    pending=[(left,right)]
    while pending:
        a,b=pending.pop(); need(type(a) is type(b),cause+' type')
        if type(b) is dict:
            need(set(a)==set(b),cause+' keys'); pending.extend((a[k],b[k]) for k in b)
        elif type(b) is list:
            need(len(a)==len(b),cause+' length'); pending.extend(zip(a,b))
        else: need(a==b,cause+' value')


def selected(base,name):
    p=PurePosixPath(name)
    need(type(name) is str and not p.is_absolute() and str(p)==name and '..' not in p.parts,'selected relative path')
    return base.joinpath(*p.parts)


def main():
    p=argparse.ArgumentParser(description=__doc__); g=p.add_mutually_exclusive_group(required=True)
    g.add_argument('--original-root',type=Path); g.add_argument('--payload',type=Path)
    p.add_argument('--manifest',type=Path); p.add_argument('--manifest-blob')
    a=p.parse_args(); pinraw,_=read(Path(__file__).with_name('INPUTS.json'))
    need(blob(pinraw)==PIN,'independent saved input selection'); packet=decode(pinraw)
    same(packet['source_revision'],REV,'fixed reviewed source')
    base=(a.original_root or a.payload).absolute(); need(base.resolve(strict=True)==base,'canonical selected root')
    manifest_count=None
    if a.payload:
        need(a.manifest is not None and a.manifest_blob is not None,'externally selected manifest required')
        raw,_=read(a.manifest); need(blob(raw)==a.manifest_blob,'selected manifest object'); m=decode(raw)
        same(m['schema'],'late-recipe-metadata-curation-manifest/1','manifest schema')
        same(m['source_revision'],REV,'manifest producing source')
        same(m['real_intake_streams'],dict(stdout='absent; not redirected',stderr='absent; not redirected',reconstructed=False),'missing real streams')
        same(m['run_file_counts'],dict(original_files=11,post_run_provenance_metadata=1,retained_files=12),'run count')
        same([m[k] for k in ('workers','queries','encoding_calls','profile_identities')],[0,0,0,None],'manifest no execution authority')
        names=[]
        for row in m['records']:
            same(set(row),{'path','bytes','mode','blob','sha256','origin'},'manifest row fields')
            data,mode=read(selected(base,row['path'])); same([len(data),mode,blob(data),hashlib.sha256(data).hexdigest()],
                [row[k] for k in ('bytes','mode','blob','sha256')],'whole member '+row['path']); names.append(row['path'])
        need(len(names)==len(set(names))==60,'complete manifest membership')
        same(read(base/'manifest.json')[0],raw,'retained selected manifest bytes')
        actual=[]
        for f in base.rglob('*'):
            need(not f.is_symlink(),'no symlink member')
            if f.is_file(): actual.append(f.relative_to(base).as_posix())
            else: need(f.is_dir(),'no special member')
        same(sorted(actual),sorted(names+['manifest.json']),'no unlisted payload files'); manifest_count=len(actual)
    else: need(a.manifest is None and a.manifest_blob is None,'manifest belongs to explicit payload mode')
    buffers={}
    for row in packet['files']:
        raw,mode=read(selected(base,row['original_relative'] if a.original_root else row['neutral']))
        same([len(raw),blob(raw),mode],[row['bytes'],row['blob'],row['mode']],'fixed input '+row['neutral'])
        buffers[row['neutral']]=raw
    root=packet['recorded_repository']; run=root+'/'+packet['run_relative']; report=lambda n:decode(buffers[n])
    need(len(list((base/packet['run_relative'] if a.original_root else base/'run').iterdir()))==12,'exact run tree')
    hold=report('manual/RECIPE-HOLDOUTS.json'); extra=report('manual/RECIPE-EXTRA.json')
    same(hold['closed_control_ids'],IDS,'frozen four controls'); need(len(hold['records'])==19,'original nineteen')
    same([x['id'] for x in hold['records'][:4]],['exact-'+x for x in IDS],'original four positives')
    same(extra['original_records_unchanged'],19,'additive separation')
    selected_n06=buffers['manual/approvals/N06-source-bytes.json']
    alternative=buffers['manual/fixtures/equal-length-unselected-N06-record.json']
    need(len(selected_n06)==len(alternative)==16164 and selected_n06[2]==32 and alternative[2]==9 and
         selected_n06[:2]==alternative[:2] and selected_n06[3:]==alternative[3:] and blob(selected_n06)!=blob(alternative),'equal-length exact mutation')
    same(decode(alternative),decode(selected_n06),'same parsed alternate')
    baseline=report('manual/approvals/original29.json'); expected_rows=[]
    for name,(size,digest,git,filename,total) in zip(IDS,WORKERS):
        record=report('manual/approvals/'+name+'.json')
        same(set(record),set(baseline),'complete approval fields')
        same(record['members'][:-1],baseline['members'][:-1],'all42 baseline rows')
        same(record['members'][-1],dict(module='surface.tools.worker',physical=PREFIX+'late/'+filename,
             logical='surface/tools/worker.py',package=False,git=git,blob=digest,bytes=size),'independent worker source association')
        same([record['member_count'],record['source_bytes'],record['compiler_revision'],record['contract_revision']],
             [43,total,'5408a710bedab77964115d64e59d782ee22d65cc','48600144e9b8a93262714b1bdd272506c50aeb72'],'full source metadata')
        same(record['bootstrap'],baseline['bootstrap'],'bootstrap metadata'); same(record['query'],baseline['query'],'historical query metadata')
        need(sum(r['bytes'] for r in record['members'])==total and len(record['members'])==43,'source-byte sum')
        expected_rows.append(dict(id=name,member_count=43,source_bytes=total,approval_blob=blob(buffers['manual/approvals/'+name+'.json'])))
    positives=4+2*15+2; mock_reads=positives*(2+43+1)*2+9*46+2+1+46+3+46
    same([positives,mock_reads,4*2*46],[36,3824,368],'independent count equations')
    for mode,name in enumerate(('normal','optimized')):
        expected=dict(status='pure-late-recipe-pass',optimization=mode,frozen_positives=4,frozen_refusals=15,
            positive_calls=positives,additive_refusals=[extra['record']['id']],
            length_only_fault_controls=['equal-length-case-distinguishes-omitted-blob-check'],strict_controls=STRICT,
            static_controls=[x+'/39-compiler-and-original-request' for x in IDS]+['prospective-order-no-capture'],
            refusals=[x['id'] for x in hold['records'][4:]],guards=GUARDS,mock_Git_reads=mock_reads,
            actual_Git_processes=0,recipe_blob=RECIPE,source_profile_identities_frozen=False,limits=LIMIT)
        same(report('run/'+name+'.json'),expected,'complete pure report '+name)
        same(buffers['run/'+name+'.stdout'],PASS,'complete saved pure stdout'); same(buffers['run/'+name+'.stderr'],b'','saved pure stderr')
        flags=['-I','-S','-B']+(['-O'] if mode else [])
        inv=report('run/'+name+'-invocation.json')
        same(inv,dict(argv=['/usr/sbin/python3',*flags,root+'/'+PREFIX+'late/check_recipe.py','--root',root,'--output',run+'/'+name+'.json'],
            exit_code=0,seconds=(0.2148419640143402,0.1648532369872555)[mode],scope='actual plain metadata process; child guards exclude worker/encoder/import effects'),'complete saved pure invocation')
        same(report('run/real-'+name+'.json'),dict(status='passed-real-readonly-Git-metadata',optimization=mode,
             recipe_blob=RECIPE,rows=expected_rows,counts=dict(Git=368,encoder=0,capture=0,Source_import=0,network=0,unexpected_process=0),
             source_profile_identities_frozen=False,workers=0,queries=0),'complete real Git report '+name)
    s=report('run/selection.json')
    same(s,dict(scope='Root-approved plain metadata checker only; no encoder/worker/Source/helper or query execution',
        source_revision=REV,recipe_blob=RECIPE,modes=[0,1],outputs=run,actual_late_workers=0,capture_authorized=False),'external Root metadata selection')
    att=report('run/Root-real-intake-provenance.json')
    same(att['schema'],'Root-post-run-metadata-provenance-attestation/1','post-run attestation schema')
    same(att['source_revision'],REV,'post-run source'); same(att['script'],dict(path=root+'/.local/object-model-research/late-recipe-real-intake.py',bytes=3082,blob='aee356a89b6736729761bdbe5edb71f26671bfd4'),'post-run script')
    for mode,obs in enumerate(att['observations']):
        name=('normal','optimized')[mode]; raw=buffers['run/real-'+name+'.json']
        same(obs,dict(mode=mode,explicit_env_overrides=dict(PATH='/usr/sbin:/usr/bin:/bin'),
            argv=['/usr/sbin/python3','-I','-S','-B',*(['-O'] if mode else []),'.local/object-model-research/late-recipe-real-intake.py'],
            cwd=root,exit_code_observed_in_exec_tool=0,report=dict(path=run+'/real-'+name+'.json',bytes=len(raw),blob=blob(raw)),
            raw_stdout_stderr_retained=False),'post-run observation')
    need(len(att['observations'])==2,'two post-run metadata attestations')
    print(json.dumps(dict(status='passed-saved-late-recipe-consistency',basis='original' if a.original_root else 'relocated',
        fixed_inputs=len(buffers),manifest_members=manifest_count,modes=2,per_mode=dict(frozen_positives=4,frozen_refusals=15,
        additive_refusals=1,length_only_faults=1,strict_controls=16,static_controls=5,positive_calls=positives,mock_Git_reads=mock_reads,real_Git_reads=368),
        workers=0,queries=0,encoded_profiles=0,real_intake_raw_streams='absent; only post-run Root attestation retained',
        limits='Saved consistency and reviewed source correspondence, not execution authentication, historical inode reconstruction, actual recipe rerun, installation/runtime authority or worker/query qualification.'),indent=2))


if __name__=='__main__':
    def audit(event,args):
        if event.startswith('socket.') or event in ('subprocess.Popen','os.system','os.exec','os.posix_spawn','os.fork') or event=='import' and (args[0]=='surface' or args[0].startswith('surface.')):
            raise RuntimeError('saved data only: '+event)
        if event=='open' and type(args[2]) is int and args[2] & (os.O_WRONLY|os.O_RDWR|os.O_CREAT|os.O_TRUNC|os.O_APPEND):
            raise RuntimeError('saved reader forbids writes')
    sys.addaudithook(audit)
    main()
