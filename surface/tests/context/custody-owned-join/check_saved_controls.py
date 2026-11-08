# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Exercise six frozen saved-data faults without running producer code."""
from pathlib import Path
import argparse
import json,hashlib,shutil,subprocess,sys
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--evidence',type=Path,required=True)
parser.add_argument('--artifacts',type=Path,required=True)
args=parser.parse_args()
SOURCE=args.evidence.resolve(strict=True);BASE=args.artifacts.absolute()
if BASE.exists() or BASE.is_symlink():raise ValueError('fresh artifacts root required')
if SOURCE==BASE or SOURCE in BASE.parents:raise ValueError('artifacts must be outside evidence')
BASE.mkdir(mode=0o700)
READER=Path(__file__).resolve().with_name('check_saved.py')
def need(x,why):
    if not x:raise ValueError(why)
def canon(v):return json.dumps(v,sort_keys=True,separators=(',',':'),ensure_ascii=False,allow_nan=False).encode()
b=READER.read_bytes();need(hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()=='b77bc55d50e96db81c35a194cf4d1489f4527c72','reviewed reader changed')
expected=[('worker-tail','saved byte object differs'),('host-interface','saved byte object differs'),('stdin-request','saved byte object differs'),('post-LF','complete copied final input differs'),('unused-extra','closed run34 membership'),('report-guards','saved byte object differs')]
rows=[]
for mode in (0,1):
    argv=[sys.executable,'-I','-S','-B']+(['-O'] if mode else[])+[str(READER),'--evidence',str(SOURCE)]
    result=subprocess.run(argv,capture_output=True,timeout=30)
    (BASE/f'saved-{mode}.stdout').write_bytes(result.stdout);(BASE/f'saved-{mode}.stderr').write_bytes(result.stderr)
    need(result.returncode==0 and result.stderr==b'','adjacent intact process')
    baseline=json.loads(result.stdout);need(baseline['status']=='passed-saved-owned-join','adjacent intact baseline')
    for name,reason in expected:
        copy=BASE/f'fault-{mode}-{name}';need(not copy.exists(),'fresh fault copy');shutil.copytree(SOURCE,copy)
        if name=='worker-tail':
            p=copy/'run/J01-healthy-worker-stdout.bin';p.write_bytes(p.read_bytes()[:-1])
        elif name=='host-interface':
            p=copy/'run/J01-healthy-host0-stdout.bin';v=json.loads(p.read_bytes());v['interface']['unselected_control']=True;p.write_bytes(canon(v)+b'\n')
        elif name=='stdin-request':
            p=copy/'run/J01-healthy-stdin.bin';v=json.loads(p.read_bytes());v['request']['source']=json.loads((copy/'manual/DATA.json').read_bytes())['records'][2]['source'];p.write_bytes(canon(v)+b'\n')
        elif name=='post-LF':
            p=copy/'case/m0/provider-drift/providers/reader.vive';need(p.read_bytes().endswith(b'\n\n'),'independent LF precondition');p.write_bytes(p.read_bytes()[:-1])
        elif name=='unused-extra':
            (copy/'run/J02-unused-facts.json').write_bytes(b'{}\n')
        else:
            p=copy/'run/report.json';v=json.loads(p.read_bytes());v['guards'][0],v['guards'][1]=v['guards'][1],v['guards'][0];p.write_bytes(canon(v)+b'\n')
        args=[sys.executable,'-I','-S','-B']+(['-O'] if mode else[])+[str(READER),'--evidence',str(copy)]
        result=subprocess.run(args,capture_output=True,timeout=30)
        stem=f'corruption-{mode}-{name}';(BASE/(stem+'.stdout')).write_bytes(result.stdout);(BASE/(stem+'.stderr')).write_bytes(result.stderr)
        diagnostic=json.loads(result.stderr);need(result.returncode==1 and result.stdout==b'' and diagnostic['status']=='failed-saved-inspection' and reason in diagnostic['reason'],'wrong corruption outcome '+name)
        rows.append(dict(mode=mode,case=name,returncode=result.returncode,diagnostic=diagnostic,scope='immutable byte binding' if name not in ('post-LF','unused-extra') else 'post-state or closed-membership behavior'))
        shutil.rmtree(copy)
report={'schema':'Root-owned-join-saved-corruptions/1','reader_blob':'b77bc55d50e96db81c35a194cf4d1489f4527c72','adjacent_intact_modes':[0,1],'negative_cases_per_mode':6,'trials':rows,'all_expected_refused':True,'target_replays':0,'limits':'Worker/host/stdin/report tampering refuses at immutable byte binding; those controls do not separately reach later semantic comparison branches. LF and extra-file controls reach their specific behavior. Trial copies retired after consumers; originals/payload unchanged.'}
(BASE/'corruptions.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({'all_expected_refused':True,'trials':len(rows),'target_replays':0,'temporary_trial_copies_retired':12}))
