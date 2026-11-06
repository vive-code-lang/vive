"""Check accountant source/gate refusals without importing a tokenizer."""
import argparse
import builtins
from contextlib import redirect_stderr
from copy import deepcopy
import importlib.util
import json
import io
from pathlib import Path
import sys
import tempfile

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[3]
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--report',type=Path,required=True)
args=parser.parse_args()
source=HERE/'account.py'
compile(source.read_text(),str(source),'exec')
original_import=builtins.__import__
def blocked(name,*args,**kwargs):
    if name=='tiktoken' or name.startswith('tiktoken.'):
        raise RuntimeError('tokenizer must not be imported during gate tests')
    return original_import(name,*args,**kwargs)
builtins.__import__=blocked
spec=importlib.util.spec_from_file_location('_private_owner_account_preflight',source)
m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
m.ROOT=ROOT
binding='9b2b4f1813f1c0ca9bb6fc479db67e365908129e:surface/authoring/count-resource/accounting/inventory.json'
inventory,origin=m.load_inventory(binding)
files,origins=m.validate_sources(inventory)
rejected=[]
for label,edit in [
    ('changed-source-blob',lambda x:x['components']['S'].__setitem__('git_blob','0'*40)),
    ('changed-source-bytes',lambda x:x['components']['P'].__setitem__('utf8_bytes',1)),
    ('missing-common-host',lambda x:x['ledgers']['native_fixture_authored_inputs']['Surface'].remove('H0')),
    ('omitted-qualification-version',lambda x:x['qualification_union'].pop()),
]:
    changed=deepcopy(inventory);edit(changed)
    try:m.validate_sources(changed)
    except ValueError:rejected.append(label)
    else:raise ValueError('changed inventory accepted: '+label)
try:m.load_inventory('0'*40+':'+m.INVENTORY)
except ValueError:rejected.append('unreviewed-freeze')
else:raise ValueError('unreviewed freeze accepted')
commands=[]
counter_calls=[]
def forbidden_counter():
    counter_calls.append('called');raise RuntimeError('load_counter must not run on a failed gate')
m.load_counter=forbidden_counter
def checkpoint(row):
    if row is not None:commands.append(row)
with tempfile.TemporaryDirectory(dir=ROOT/'.local',prefix='owner-cost-preflight-') as directory:
    out=Path(directory)
    for name in ('full','negative'):
        artifacts=ROOT/inventory['gates'][name]['default_artifacts']
        m.replay_gate(name,inventory['gates'][name],artifacts,Path(inventory['origin_root']),out,checkpoint)
    bad=out/'bad';bad.mkdir();(bad/'report.json').write_text('{"status":"passed"}\n')
    before=len(commands)
    try:m.replay_gate('bad-raw',inventory['gates']['full'],bad,ROOT,out,checkpoint)
    except ValueError:rejected.append('passed-label-without-raw-gate')
    else:raise ValueError('passed label alone accepted')
    if len(commands)!=before:raise ValueError('bad raw launched an auditor')
    changed=deepcopy(inventory['gates']['full']);changed['report_sha256']='0'*64
    try:m.replay_gate('changed-raw',changed,ROOT/changed['default_artifacts'],ROOT,out,checkpoint)
    except ValueError:rejected.append('changed-raw-identity')
    else:raise ValueError('changed raw identity accepted')
    # Exercise the actual committed accountant main. Every controlled call must
    # fail before tokenizer loading; temporary failure reports are not language receipts.
    old_loader,old_argv=m.load_inventory,sys.argv
    try:
        common=['account.py','--binding',binding,'--negative-artifacts',
            str(ROOT/inventory['gates']['negative']['default_artifacts']),'--origin-root',str(ROOT)]
        sys.argv=[*common,'--out',str(out/'failed-raw-main'),'--full-artifacts',str(bad)]
        with redirect_stderr(io.StringIO()):code=m.main()
        if code!=1:raise ValueError('bad raw main did not fail')
        rejected.append('main-bad-gate-before-load_counter')
        changed=deepcopy(inventory);changed['components']['S']['git_blob']='0'*40
        m.load_inventory=lambda _: (changed,origin)
        sys.argv=[*common,'--out',str(out/'failed-source-main'),'--full-artifacts',
            str(ROOT/inventory['gates']['full']['default_artifacts'])]
        with redirect_stderr(io.StringIO()):code=m.main()
        if code!=1:raise ValueError('changed source main did not fail')
        rejected.append('main-changed-source-before-load_counter')
        m.load_inventory=old_loader
        sys.argv=[*common,'--out',str(out/'failed-reader-main'),'--full-artifacts',
            str(ROOT/inventory['gates']['full']['default_artifacts']),
            '--origin-root',str(ROOT/'wrong-origin-unitdata')]
        with redirect_stderr(io.StringIO()):code=m.main()
        failed=json.loads((out/'failed-reader-main/report.json').read_text())
        if code!=1 or len(failed['commands'])!=1 or failed['commands'][0]['returncode']==0:
            raise ValueError('independent reader did not actually reject the wrong original origin')
        rejected.append('main-actual-reader-failure-before-load_counter')
    finally:m.load_inventory,sys.argv=old_loader,old_argv
if counter_calls:raise ValueError('failed gates reached load_counter')
if len(commands)!=4 or any(x['outcome']!='completed' or x['returncode']!=0 for x in commands):
    raise ValueError('normal/optimized independent gates incomplete')
if 'tiktoken' in sys.modules:raise ValueError('tokenizer was imported')
result=dict(status='passed-precount-source-and-historical-gates',classification='Python/Git read-only checks; no tokenizer or language target execution',
    immutable_inventory=origin,components=9,qualification_source_versions=50,independent_reader_commands=4,
    rejected_controls=rejected,load_counter_calls=0,tokenizer_imported=False,counts_executed=False)
args.report.parent.mkdir(parents=True,exist_ok=True)
args.report.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result))
