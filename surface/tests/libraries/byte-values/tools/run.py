"""Normal Bytes projection tools and separate informed postimplementation controls."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
CORE = ROOT / 'core'
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('out', type=Path)
parser.add_argument('--head', required=True)
args = parser.parse_args()
OUT = args.out.resolve(); OUT.mkdir(parents=True, exist_ok=False)
WORK = OUT / 'work'
LAKE = ROOT / '.local/spec-tools/lean-4.19.0-linux/bin/lake'
HOST = CORE / '.lake/build/bin/declarations'


def require(value, message):
    if not value: raise ValueError(message)


def digest(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def head(): return subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip()


guarded = [*sorted((ROOT/'surface/compiler').glob('*.py')),
           *sorted(p for p in HERE.parent.rglob('*') if p.is_file() and '__pycache__' not in p.parts),
           HERE.parent.parent/'mutable-bytes/provider.vive']
inputs = {str(p.relative_to(ROOT)):digest(p) for p in guarded}
for name in inputs:
    target=OUT/'captured'/name;target.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(ROOT/name,target)
for name in ['source.vive','mutable.vive','provider.vive']:
    target=WORK/'byte-values'/name;target.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(HERE.parent/name,target)
(WORK/'mutable-bytes').mkdir();shutil.copy2(HERE.parent.parent/'mutable-bytes/provider.vive',WORK/'mutable-bytes/provider.vive')
plan=json.loads((HERE/'CASES.json').read_text());apis=json.loads((HERE.parent/'APIS.json').read_text())['entries']
tool_paths={name:CORE/'.lake/build/bin'/name for name in ['vive','nativeC']}
tool_paths.update(lake=LAKE,cc=Path(shutil.which('cc')).resolve())
tool_ids={name:dict(path=str(path),sha256=digest(path)) for name,path in tool_paths.items()}
report=dict(status='running',head=args.head,inputs=inputs,tools=tool_ids,plan=plan,commands=[],CLI_commands=0,
            edited_reference=[],edited_native=[],dynamic_reference=[],dynamic_native=[],cleanup=[],
            host=dict(binary_before=digest(HOST),requests=[]),limits=plan['limits'])


def save(): (OUT/'report.json').write_text(json.dumps(report,indent=2)+'\n')


def guard():
    require(head()==args.head,'HEAD changed')
    require(all(digest(ROOT/name)==value for name,value in inputs.items()),'compiler or original input changed')
    require(all(digest(tool_paths[name])==value['sha256'] for name,value in tool_ids.items()),'prebuilt execution tool changed')


shim=OUT/'lake'
# Keep the transparent shim simple and preserve Lake's basename for Core queries.
shim.write_text('#!'+sys.executable+'\nimport json,os,subprocess,sys,time\nfrom pathlib import Path\n'+
    'command=['+repr(str(LAKE))+',*sys.argv[1:]]\n'+
    'r=subprocess.run(command,capture_output=True,text=True)\n'+
    'record=dict(argv=command,cwd=os.getcwd(),returncode=r.returncode,stdout=r.stdout,stderr=r.stderr)\n'+
    'p=Path('+repr(str(OUT))+')/("host-build-"+str(time.time_ns())+".json")\np.write_text(json.dumps(record))\n'+
    'sys.stdout.write(r.stdout);sys.stderr.write(r.stderr);sys.exit(r.returncode)\n')
shim.chmod(0o755)


def run(label,command,expected=0,cwd=ROOT):
    require(type(expected) is int,'expected exit must be an integer')
    guard();r=subprocess.run(list(map(str,command)),cwd=cwd,text=True,capture_output=True,timeout=650)
    report['commands'].append(dict(label=label,argv=list(map(str,command)),cwd=str(cwd),returncode=r.returncode,
                                   expected_exit=expected,stdout=r.stdout,stderr=r.stderr));save()
    require(r.returncode==expected,label+': '+r.stderr[-2500:]);guard();return r.stdout if expected==0 else r.stderr


def cli(label,arguments,mutable=False,context=False,expected=0):
    command=[sys.executable,'-m','surface.tools.context'] if context else [sys.executable,ROOT/'surface/vive']
    options=['--core-library',WORK/'byte-values/provider.vive','--core-query','compiled','--lake',shim] if mutable else []
    report['CLI_commands']+=1
    result=run(label,[*command,*arguments,*options],expected)
    return json.loads(result) if result.strip() else None


def expected_reference(row):
    return dict(id=row['id'],**row['expected'],bytes=row['final_bytes'],memory_count=1,
                allocations=0,owners_created=0,owners_released=[],elements_held=0)


def observe(label,program,row,bucket):
    tape=OUT/(label+'-inputs.json');tape.write_text(json.dumps([row])+'\n')
    actual=json.loads(run(label+'-reference',[LAKE,'env','lean','--run',HERE.parent/'Reference.lean',program,'surface_export',tape],cwd=CORE))
    require(actual==[expected_reference(row)],'informed Reference mismatch '+repr(actual));report[bucket+'_reference'].extend(actual)
    c=OUT/(label+'.c');c.write_text(run(label+'-export',[CORE/'.lake/build/bin/nativeC','export',program,'surface_export','vive_informed_bytes']))
    # Public ABI and observations are independently authored for one scalar result.
    observer=OUT/(label+'-observer.c')
    backing=','.join(map(str,[165,*row['bytes'],90]));args=['data+1',str(len(row['bytes'])),*[str(v) for v in row['inputs']],'&result']
    observer.write_text('#include <stdbool.h>\n#include <stdint.h>\n#include <stddef.h>\n#include <stdio.h>\n#include <inttypes.h>\n'+
        'extern bool vive_informed_bytes(uint8_t *,size_t,'+('uint64_t,'*len(row['inputs']))+'uint64_t *);\n'+
        'int main(void){uint8_t data['+str(len(row['bytes'])+2)+']={'+backing+'};uint64_t result=987654321;bool ok=vive_informed_bytes('+','.join(args)+');\n'+
        'printf("{\\"ok\\":%s,\\"output\\":%" PRIu64 ",\\"bytes\\":[",ok?"true":"false",result);\n'+
        ''.join('printf("'+(',' if i else '')+'%u",(unsigned)data['+str(i+1)+']);\n' for i in range(len(row['bytes'])))+
        'printf("],\\"canaries\\":%s}\\n",data[0]==165&&data['+str(len(row['bytes'])+1)+']==90?"true":"false");return 0;}\n')
    binary=OUT/(label+'-observe')
    run(label+'-compile',[shutil.which('cc'),'-O3','-std=c11','-Wall','-Wextra','-I',CORE/'runtime',c,observer,'-o',binary])
    actual=json.loads(run(label+'-native',[binary]));wanted=dict(ok=row['expected']['ok'],output=row['expected']['words'][0] if row['expected']['ok'] else 987654321,bytes=row['final_bytes'],canaries=True)
    require(actual==wanted,'informed native mismatch '+repr(actual));report[bucket+'_native'].append(dict(id=row['id'],label=label,**actual))
    require(not any(str(binary) in line for line in subprocess.check_output(['ps','-eo','args'],text=True).splitlines()),'owned executable active')
    stat=binary.stat();binary.unlink();report['cleanup'].append(dict(path=str(binary),logical_bytes=stat.st_size,allocated_bytes=stat.st_blocks*512));save()


try:
    guard();view=WORK/'byte-values/source.vive';edit=WORK/'byte-values/mutable.vive'
    provider_before={str(p):p.read_bytes() for p in [WORK/'byte-values/provider.vive',WORK/'mutable-bytes/provider.vive']}
    originals={str(p):p.read_bytes() for p in [view,edit]}
    for mutable,source in [(False,view),(True,edit)]: cli(('edit' if mutable else 'view')+'-check',['check',source],mutable)
    for key,expected in apis.items():
        form,entry=key.split('/');mutable=form=='edit';source=edit if mutable else view
        require(cli('api-'+form+'-'+entry,['api',source,'--entry',entry],mutable)==expected,'frozen manual API '+key)
    for key,functions in plan['contexts'].items():
        form,entry=key.split('/');mutable=form=='edit';source=edit if mutable else view
        found=cli('context-'+form+'-'+entry,[source,'--entry',entry,'--dependencies'],mutable,context=True)
        require(set(found['functions'])==set(functions),'frozen dependency context '+key)
        require(found['functions'][entry]['parameters'][0]==['input','Bytes','edit' if mutable else 'view'],'exact access context')
    inspected=cli('inspect',['edit','inspect',edit,'--entry','read'],True)
    require(inspected['body']==plan['edit']['original_body'],'original edit body')
    body=OUT/'replacement.txt';body.write_text(plan['edit']['replacement_body'])
    applied=cli('apply',['edit','apply',edit,'--entry','read','--expect',inspected['revision'],'--body-file',body],True)
    changed=originals[str(edit)].replace(plan['edit']['original_body'].encode(),body.read_bytes(),1)
    require(edit.read_bytes()==changed and view.read_bytes()==originals[str(view)],'exact physical edit only')
    require(cli('edited-api',['api',edit,'--entry','read'],True)==apis['edit/read'],'unchanged edited API')
    fresh=cli('edited-context',[edit,'--entry','read','--dependencies'],True,context=True)
    require(fresh['functions']['read']['body']==plan['edit']['replacement_body'],'fresh edited context body')
    stale=cli('stale-apply',['edit','apply',edit,'--entry','read','--expect',inspected['revision'],'--body-file',body],True,expected=2)
    require(stale['code']=='E_STALE' and edit.read_bytes()==changed,'expected stale/no mutation')
    body.write_text('{return input[index];}')
    invalid=cli('invalid-apply',['edit','apply',edit,'--entry','read','--expect',applied['revision'],'--body-file',body],True,expected=2)
    require(invalid['diagnostic']['code']=='S_UNSUPPORTED' and edit.read_bytes()==changed,'expected raw projection refusal')
    program=OUT/'edited.vive'
    cli('edited-emit',['emit-core-export',edit,'--entry','read','--calls','shared','--output',program],True)
    run('edited-check',[CORE/'.lake/build/bin/vive','check',program]);observe('edited',program,plan['edit']['case'],'edited')
    require(report['CLI_commands']==plan['normal_CLI_commands'],'normal CLI command count')
    snapshot=json.loads(run('informed-provider-snapshot',[HOST,'--snapshot',WORK/'byte-values/provider.vive']))
    sys.path.insert(0,str(ROOT))
    from surface.compiler.core_calls import CoreLibrary
    from surface.compiler.modules import load
    from surface.compiler.frontend import Emitter
    from surface.compiler.shared import emit_shared
    for route in plan['informed_dynamic_indices']['routes']:
        for row in plan['informed_dynamic_indices']['cases']:
            label=route+'-'+row['entry'];folder=OUT/label;folder.mkdir()
            library=CoreLibrary.for_source(WORK/'byte-values/provider.vive',snapshot['interface'],folder)
            value=load(HERE/plan['informed_dynamic_indices']['source'],library)
            text,mapping=Emitter(value).program_export(row['entry']) if route=='inline' else emit_shared(value,row['entry'])
            target=folder/'program.vive';target.write_text(text);(folder/'map.json').write_text(json.dumps(mapping)+'\n')
            run(label+'-check',[CORE/'.lake/build/bin/vive','check',target]);observe(label,target,row,'dynamic')
    require(all(p.read_bytes()==data for p,data in [(Path(p),d) for p,d in provider_before.items()]),'provider files changed')
    report['host'].update(binary_after=digest(HOST),requests=[json.loads(p.read_text()) for p in sorted(OUT.glob('host-build-*.json'))])
    require(all(r['returncode']==0 and r['argv'][1:]==['build','declarations'] for r in report['host']['requests']),'actual declaration host requests')
    require(len(report['edited_reference'])==len(report['edited_native'])==1 and len(report['dynamic_reference'])==len(report['dynamic_native'])==4 and len(report['cleanup'])==5,'separate informed cohorts')
    guard();report.update(status='passed',original_inspection=inspected,applied=applied);save()
    print(json.dumps(dict(status='passed',CLI_commands=30,total_commands=len(report['commands']),host_requests=len(report['host']['requests']),edited_Reference=1,edited_native=1,dynamic_Reference=4,dynamic_native=4)),flush=True)
except Exception as error:
    report.update(status='failed',error=str(error));save();raise
