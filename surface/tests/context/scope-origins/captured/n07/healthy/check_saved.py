# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Four N07 saved W records only; no controller/compiler/helper/worker import."""
import argparse,hashlib,json,os,stat,sys
from pathlib import Path
sys.dont_write_bytecode=True
REV='80e823ddefce1503fdd08ce86512c66424a52fa6';REPORT='cc60e1e534d7a251f5efe3d23812fbb3be20d4fb'
MANIFEST='f2c32253f3c453a2ab083f523594149e558bba43';READER='4ee0261f29ff5d0f6ad84a90c541b72760c5916e'
EXECUTION='1769fef0fc36fdcc8b06748b3b7724a54eb29b76';ORIGIN=Path('/tmp/vive-origin-n07-healthy-20261107-01')
RUN=Path('/home/shahzad/~~/vive/.local/object-model-research/scoped-origin-n07-healthy-01')
PUBLIC='surface/tests/context/scope-origins/captured/';HERE=PUBLIC+'n07/healthy/'
def need(v,m):
 if not v:raise ValueError(m)
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def identity(s):return[s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns,s.st_mode]
def read(p):
 need(p.is_absolute()and p.resolve(strict=True)==p,'canonical selected regular file')
 with os.fdopen(os.open(p,os.O_RDONLY|os.O_NONBLOCK|os.O_CLOEXEC|os.O_NOFOLLOW),'rb')as f:
  s=os.fstat(f.fileno());need(stat.S_ISREG(s.st_mode),'regular selected file');raw=f.read();z=os.fstat(f.fileno())
 need(identity(s)==identity(z)==identity(p.lstat()),'changed while read');return raw,s

def inspect(a):
 for p in(a.run,a.case_files,a.manual):need(p.is_absolute()and p.resolve(strict=True)==p and p.is_dir(),'canonical selected roots')
 source,_=read(a.reader);need(len(source)==4851 and blob(source)==READER,'exact preimplementation pure reader')
 m=dict(__file__=str(a.reader),__name__='N07_saved_pure_reader');exec(compile(source,str(a.reader),'exec',dont_inherit=True),m)
 same,decode=m['same'],m['strict_json']
 raw,_=read(a.manual/'MANIFEST.json');same(blob(raw),MANIFEST,'independent manual seal');manifest=decode(raw);data={}
 for row in manifest['files']:
  raw,_=read(a.manual/row['name']);same([len(raw),blob(raw),hashlib.sha256(raw).hexdigest()],[row['bytes'],row['blob'],row['sha256']],'same authenticated manual bytes');data[row['name']]=raw
 reader=m['Reader'](a.manual);inputs=decode(data['INPUTS.json']);expected=decode(data['EXPECTED-W.json']);fact_literal=decode(data['SOURCE-FACTS.json'])['record']['expected_facts']
 raw,_=read(a.run/'report.json');same([len(raw),blob(raw)],[33001,REPORT],'Root-selected completed report');d=decode(raw)
 same([d['schema'],d['status'],d['source_revision'],d['first_failure'],d['failures']],['N07-four-healthy-controller/1','passed-four-N07-healthy-workers',REV,None,[]],'complete producer envelope')
 same([d[k]for k in('workers_completed','workers_validated','worker_reported_queries','source_predicted_snapshot_invocations','source_predicted_query_child_attempts','independent_inner_query_count')],[4,4,8,8,8,None],'observed versus predicted counts')
 same(d['modes'],{str(n):dict(completed=2,validated=2,reported_queries=4)for n in(0,1)},'two mode completion counts')
 same(d['guards'],['initial','before-staging','before-first-worker']+[x+':'+str(n)for n in range(4)for x in('before','after')]+['final','finally'],'complete recorded guard order')
 selected_raw,_=read(a.selection);same([len(selected_raw),blob(selected_raw)],[3910,EXECUTION],'external Root live selection');selection=decode(selected_raw)
 same([selection['artifacts'],selection['case_root']],[str(RUN),str(ORIGIN)],'recorded output roots')
 same(d['controller_python'],dict(logical=selection['interpreter']['invocation'],canonical=selection['interpreter']['canonical'],logical_identity=selection['interpreter']['logical_identity']),'recorded caller image/link association')
 selectors=[]
 def select(git,path,size,h):selectors.append(dict(git=git,path=path,bytes=size,blob=h))
 select('bc7c5c9d8a2efe4c4a32ba1e24e1361d047e7e81',HERE+'execution-selection.json',3910,EXECUTION)
 select('91018afd83d47c70610454e6e961c6d5bd267aed',PUBLIC+'runtime-selection.json',4857,'e075bb250e9d4d690d1dba2461a3d4c7704c2039')
 select('29ceb84e8f7352fdcfb1dfd5069b660d1dec589c',PUBLIC+'approval.json',15970,'86beba47be8d0527f4b827c1cded92b6558d9323')
 select('c8e067359d506daec5dd9a626baf6a98079b419a',HERE+'MANIFEST.json',2028,MANIFEST)
 for row in manifest['files']:select('c8e067359d506daec5dd9a626baf6a98079b419a',HERE+row['name'],row['bytes'],row['blob'])
 select('1ca3c41ed9c8f5aea5f9dc9765c088eb78212f4e',HERE+'reader.py',4851,READER)
 select('cac427124d108c63186d4c3981f0f89092243b56',PUBLIC+'installation.py',7224,'0ff601574828a3aaf14887a51ef868c205c5826f')
 select('9f0965290b976fcf078c164bea7a1db35812a1ff','surface/tests/cross_layer/process-smoke/approval.json',2076,'f3b1d26cf8ffc257fed68ca4a40b4d8d8edf37c7')
 select('fb8bf7aebac174bc1d93c6fa748238e9a820ce58','surface/tests/cross_layer/linux_processes.py',4686,'ac4b2db41d7bb290bc9c78144357560458f64e59');same(d['inputs'],selectors,'exact17 input provenance associations')
 planned=[];case_expected={};aliases=[];directories={str(ORIGIN)}
 for state in inputs['states']:
  base=Path(state['case_root']);directories|={str(base),*(str(base/x)for x in('pair','providers','requests'))}
  for row in[state['source'],state['provider_entry'],*state['regular_providers']]:case_expected[row['path']]=dict(bytes=row['bytes'],blob=row['blob'],mode=int(row['mode'],8))
  alias=state['import_alias'];record=d['case_inputs'][alias['path']]
  same([record['kind'],record['target'],record['canonical'],record['identity'][2],stat.S_IMODE(record['identity'][5])],['symlink',alias['target'],state['loaded_canonical_provider'],alias['link_bytes'],0o777],'exact historical alias association')
  need(stat.S_ISLNK(record['identity'][5]),'recorded symlink kind');aliases.append(dict(path=alias['path'],**record))
 for n,row in enumerate(inputs['actors']):
  state,mode=('A','B')[n//2],n%2;ident='healthy-'+state+'/mode-'+str(mode);same([row['id'],row['state'],row['mode']],[ident,state,mode],'independent fixed4 order')
  request=reader.expected_request(ident);same(request,row['request_json'],'literal six-key request');path=str(ORIGIN/state/'requests'/('mode-'+str(mode)+'.json'))
  installed=Path(inputs['healthy_installation']['directory']);argv=['/usr/sbin/python3','-I','-S','-B']+(['-O']if mode else[])+[str(installed/x)for x in('captured_loader.py','profile.json','bundle.json')]+[path]
  spec=dict(index=n,id=ident,state=state,mode=mode,request=request,request_path=path,argv=argv,cwd=inputs['repository_root'],environment=inputs['environment'],timeout=600)
  for key in('id','state','mode','argv','cwd','environment','request_path'):same(spec[key],row[key],'manual complete actor settings')
  planned.append(spec);case_expected[path]=dict(bytes=row['request_bytes'],blob=row['request_blob'],mode=int(row['request_mode'],8))
 same(d['planned'],planned,'four exact planned actors');need(len(d['actors'])==4,'complete actual actors')
 files={r['path']:r for r in d['files']};need(len(files)==len(d['files'])==20,'exact20 regular file records');stream_paths={str(RUN/'workers'/str(n).zfill(2)/ch)for n in range(4)for ch in('stdout.bin','stderr.bin')}
 same(sorted(files),sorted(set(case_expected)|stream_paths),'all12case plus8stream records')
 for path,row in files.items():
  old=Path(path);p=a.case_files/old.relative_to(ORIGIN)if path in case_expected else a.run/old.relative_to(RUN);raw,physical=read(p)
  need(len(row['identity'])==6 and all(type(x)is int for x in row['identity']),'identity6 types')
  same([len(raw),blob(raw),stat.S_IMODE(physical.st_mode),row['identity'][2],stat.S_IMODE(row['identity'][5])],[row['bytes'],row['blob'],0o600,row['bytes'],0o600],'all regular bytes/blob/recorded+physicalmode')
  need(stat.S_ISREG(row['identity'][5]),'recorded regular kind')
  if path in case_expected:
   target=case_expected[path];same([len(raw),blob(raw)],[target['bytes'],target['blob']],'independent literal case input')
   same(d['case_inputs'][path],dict(kind='file',**{k:v for k,v in row.items()if k!='path'}),'reported case/file same record')
 case_paths=set(case_expected)|directories|{r['path']for r in aliases};same(sorted(d['case_inputs']),sorted(case_paths),'complete23 original case node records')
 for path in directories:
  row=d['case_inputs'][path];same(row['kind'],'directory','recorded directory');need(len(row['identity'])==6 and all(type(x)is int for x in row['identity'])and stat.S_ISDIR(row['identity'][5])and stat.S_IMODE(row['identity'][5])==0o700,'recorded directory700')
 historical=dict(schema='historical-N07-alias-lstat-records/1',recorded_origin_root=str(ORIGIN),report=dict(bytes=33001,blob=REPORT),records=sorted(aliases,key=lambda r:r['path']))
 if a.alias_records:
  raw,_=read(a.alias_records);same(decode(raw),historical,'separate historical alias records')
 else:need(a.verify_original_aliases,'restored aliases require explicit data records')
 if a.verify_original_aliases:
  same(str(a.case_files),str(ORIGIN),'original identity checks only at explicit original root')
  for path,row in d['case_inputs'].items():
   p=Path(path);s=p.lstat();same(identity(s),row['identity'],'current original case identity')
   if row['kind']=='symlink':
    same(os.readlink(p),row['target'],'current original alias target');same(str(p.resolve(strict=True)),row['canonical'],'current original canonical provider');same(identity(p.lstat()),row['identity'],'alias stable while inspected')
 queries=0
 for n,(row,spec,literal)in enumerate(zip(d['actors'],planned,expected['actors'])):
  for key,value in spec.items():same(row[key],value,'actual immutable actor association')
  same([row['outcome'],row['validated'],row['returncode']],['completed',True,0],'actual healthy status');same(literal['actor'],spec['id'],'manual W association')
  request_raw,_=read(a.case_files/Path(spec['request_path']).relative_to(ORIGIN));same(request_raw.decode(),m['canonical'](spec['request']).decode()+'\n','exact request wire')
  out,_=read(a.run/'workers'/str(n).zfill(2)/'stdout.bin');err,_=read(a.run/'workers'/str(n).zfill(2)/'stderr.bin')
  facts=reader.receive(spec['id'],sent_request=decode(request_raw),returncode=row['returncode'],stdout=out,stderr=err)
  wire=decode(out);same(wire,literal['W'],'independent complete literal W');same(facts,fact_literal,'original unchanged full fact')
  same([len(out),blob(out),hashlib.sha256(out).hexdigest()],[literal['expected_wire_bytes'],literal['expected_wire_blob'],literal['expected_wire_sha256']],'frozen complete wire prediction')
  same(row['facts_blob'],blob(m['canonical'](fact_literal)),'full facts receipt identity');count=wire['result']['dependencies']['query']['checked_queries'];same(count,2,'worker-reported queries');queries+=count
 same(queries,8,'reported total only')
 actual=set()
 for p in a.run.rglob('*'):
  need(not p.is_symlink(),'run symlink')
  if p.is_file():actual.add(p.relative_to(a.run).as_posix())
  else:need(p.is_dir(),'run special node')
 same(sorted(actual),sorted({'report.json'}|{str(Path(x).relative_to(RUN))for x in stream_paths}),'exact9 run files')
 actual_files=set();actual_dirs={'.'};alias_names={str(Path(x['path']).relative_to(ORIGIN))for x in aliases}
 for p in a.case_files.rglob('*'):
  rel=p.relative_to(a.case_files).as_posix()
  if p.is_symlink():need(a.verify_original_aliases and rel in alias_names,'unexpected restored/case symlink')
  elif p.is_file():actual_files.add(str(ORIGIN/rel))
  else:need(p.is_dir(),'case special node');actual_dirs.add(rel)
 same(sorted(actual_files),sorted(case_expected),'exact12 physical case regular files');same(sorted(actual_dirs),sorted({'.'}|{str(Path(x).relative_to(ORIGIN))for x in directories if Path(x)!=ORIGIN}),'exact case directory namespace')
 return dict(status='passed-offline-four-N07-healthy-records',producer=REV,report_blob=REPORT,manual_blob=MANIFEST,workers=4,whole_W=4,regular_files=20,alias_records=2,worker_reported_queries=8,source_predicted_snapshot_invocations=8,source_predicted_query_child_attempts=8,independent_inner_query_count=None,original_aliases_observed_now=a.verify_original_aliases,actual_worker_query_replays=0,limits='Saved record/literal consistency; guards are producer claims, no independent historical freshness or recreated-inode equivalence, timed N07 fault, current Core115 or public facts/edit authority.')
def main():
 p=argparse.ArgumentParser()
 for name in('run','case-files','manual','reader','selection','output'):p.add_argument('--'+name,type=Path,required=True)
 p.add_argument('--alias-records',type=Path);p.add_argument('--verify-original-aliases',action='store_true');a=p.parse_args();need(not a.output.exists(),'fresh output required')
 def audit(event,args):
  if event in('subprocess.Popen','os.system','os.fork','os.posix_spawn','os.kill','os.killpg','socket.connect')or event.startswith(('os.exec','ctypes.')):raise RuntimeError('offline inspector forbids process/signal/network/foreign call')
  if event=='import'and args[0].split('.')[0]in('surface','compiler','subprocess','threading'):raise RuntimeError('offline inspector forbids target imports')
 sys.addaudithook(audit)
 try:result=inspect(a);code=0
 except Exception as e:result=dict(status='refused-offline-N07',error=type(e).__name__,reason=str(e));code=1
 raw=json.dumps(result,indent=2)+'\n'
 with a.output.open('x')as f:f.write(raw)
 print(raw,end='');return code
if __name__=='__main__':raise SystemExit(main())
