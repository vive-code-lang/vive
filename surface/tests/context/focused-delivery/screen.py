"""Count retained payload components; no replacement reply or task-cost claim."""
import argparse
from copy import deepcopy
import hashlib
import importlib.metadata
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT=next(p for p in Path(__file__).resolve().parents if (p/'AGENTS.md').is_file() and (p/'surface/vive').is_file())
HERE='surface/tests/context/focused-delivery/'
AUDIT='8edc22f42117fcf1f9dff8044098495a9385a407'
AUDIT_PATH='surface/tests/context/installed-refresh/'
CODEC='efd52ddbbe86c5db87042b5cfce67dc7384fcb52'
CODEC_PATH='surface/tools/custody_format.py'
OBJECTS={
    AUDIT_PATH+'audit.py':'694fbd249dd51af2990bcee9ee215b22574531bb',
    AUDIT_PATH+'special_audit.py':'b9c531ce48727c54a17af824ef2e6f70d437f66c',
    CODEC_PATH:'96b86103cce856ae6860ed24e6e19d398914dcd2'}
VIEWS=('complete_wire','facts_expanded_component','facts_compact_component',
       'complete_dependencies_component','remaining_metadata_component')


def need(value,message):
    if not value: raise ValueError(message)


def blob(raw):return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
def wire(value):return json.dumps(value,sort_keys=True,separators=(',',':'),ensure_ascii=False,allow_nan=False).encode()+b'\n'
def write(path,value):path.write_text(json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source-revision',required=True)
    for name in ('evidence','output'):parser.add_argument('--'+name,type=Path,required=True)
    args=parser.parse_args();out=args.output.absolute();evidence=args.evidence.absolute()
    need(out.resolve()==out and not out.exists() and not out.is_relative_to(evidence),'fresh separate canonical output required')
    need(evidence.resolve(strict=True)==evidence,'canonical retained input required')
    need(re.fullmatch('[0-9a-f]{40}',args.source_revision) is not None,'full producing revision required')
    out.mkdir(mode=0o700);report=dict(status='running',source_revision=args.source_revision,
        registration='943b3d7c8ec36156839e5a746d6ff4869461e8de',python_optimize=sys.flags.optimize,
        argv=sys.argv,source_objects=[],audits=[],observations=[],first_failure=None,
        limits='Development component counts only; not additive, valid replacement replies, Core comparisons or whole-agent/source efficiency. No compiler/worker/query/native execution.')
    def save():write(out/'report.json',report)
    def git(*words):
        p=subprocess.run(['git',*words],cwd=ROOT,capture_output=True,timeout=60,check=True)
        need(not p.stderr,'Git source diagnostics');return p.stdout
    def guard():
        need(git('rev-parse','HEAD').decode().strip()==args.source_revision,'HEAD changed')
        need(not git('status','--porcelain','--untracked-files=normal'),'dirty producing checkout')
    def source(pin,path):
        raw=git('show',pin+':'+path)
        if path in OBJECTS:need(blob(raw)==OBJECTS[path],'independent helper object changed')
        target=out/'used-source'/pin/path;target.parent.mkdir(parents=True,exist_ok=True);target.write_bytes(raw)
        report['source_objects'].append(dict(git=pin,path=path,blob=blob(raw),bytes=len(raw)));return raw
    def audit(label):
        directory=out/label;directory.mkdir()
        argv=[sys.executable,'-I','-S','-B',*(['-O'] if sys.flags.optimize else []),str(out/'audit/audit.py'),
              '--root',str(evidence),'--output',str(directory/'result.json')]
        row=dict(label=label,argv=argv,status='attempted');report['audits'].append(row);save()
        p=subprocess.run(argv,cwd=out/'audit',capture_output=True,timeout=180,env=dict(LC_ALL='C',TZ='UTC'))
        (directory/'stdout.bin').write_bytes(p.stdout);(directory/'stderr.bin').write_bytes(p.stderr)
        row.update(returncode=p.returncode,status='completed');save()
        need(p.returncode==0 and not p.stdout and not p.stderr,'full retained-input audit failed')
        result=json.loads((directory/'result.json').read_bytes())
        need(result['status']=='passed-offline-installed-refresh-complete-receipt-audit','partial input audit')
        return (directory/'result.json').read_bytes()
    save()
    try:
        guard();own=source(args.source_revision,HERE+'screen.py')
        need(own==Path(__file__).read_bytes(),'executed screen differs from committed source')
        source(report['registration'],HERE+'SCREEN.md')
        (out/'audit').mkdir()
        for name in ('audit.py','special_audit.py'):(out/'audit'/name).write_bytes(source(AUDIT,AUDIT_PATH+name))
        before=audit('audit-before')
        codec=dict(__name__='_focused_screen_codec')
        exec(compile(source(CODEC,CODEC_PATH),'git:'+CODEC+':'+CODEC_PATH,'exec',dont_inherit=True),codec)
        need(importlib.metadata.version('tiktoken')=='0.12.0','pinned tiktoken0.12.0 required')
        import tiktoken
        import tiktoken.load as token_load
        original=token_load.read_file
        def refuse_network(*args,**kwargs):raise ValueError('offline tokenizer cache miss')
        token_load.read_file=refuse_network
        try:encodings={name:tiktoken.get_encoding(name) for name in ('cl100k_base','o200k_base')}
        finally:token_load.read_file=original
        report['tokenizer']=dict(package='tiktoken',version='0.12.0',encodings=list(encodings),network='forbidden on cache miss',special_tokens='ordinary text; disallowed_special=()')
        def cost(raw):return dict(utf8_bytes=len(raw),**{n:len(e.encode(raw.decode(),disallowed_special=())) for n,e in encodings.items()})
        totals={v:dict(utf8_bytes=0,cl100k_base=0,o200k_base=0) for v in VIEWS}
        watched={}
        for mode in ('normal','optimized'):
            run=evidence/'runs'/('primary-'+mode+('-02' if mode=='normal' else '-01'))
            state_totals={v:dict(utf8_bytes=0,cl100k_base=0,o200k_base=0) for v in VIEWS}
            for provider in ('ordinary','retained'):
                for state in range(1,12):
                    label=provider+'-A'+str(state).zfill(2);path=run/label/'stdout.bin';raw=path.read_bytes();watched[path]=raw
                    reply=json.loads(raw);facts=reply['result']['facts'];dependencies=reply['result']['dependencies']
                    compact=codec['encode'](facts,style='compact')
                    need(wire(codec['decode'](compact))==wire(facts),'existing lossless codec changed facts')
                    remainder=deepcopy(reply);del remainder['result']['facts'];del remainder['result']['dependencies']
                    values=(raw,wire(facts),wire(compact),wire(dependencies),wire(remainder))
                    metrics={name:cost(value) for name,value in zip(VIEWS,values)}
                    for name,counts in metrics.items():
                        for key,value in counts.items():state_totals[name][key]+=value;totals[name][key]+=value
                    report['observations'].append(dict(mode=mode,label=label,original_reply_blob=blob(raw),compact_format=compact['format'],counts=metrics));guard();save()
            report.setdefault('mode_totals',{})[mode]=state_totals
        need(len(report['observations'])==44,'incomplete original positive cohort')
        for path,raw in watched.items():need(path.read_bytes()==raw,'counted original reply changed')
        need(audit('audit-after')==before,'complete input audit changed during counting');guard()
        report.update(status='passed-focused-delivery-component-screen',totals=totals,
            interpretation='Component token counts are not additive. Components omit required receipt/protocol/teaching/retrieval/verification/failure/repair costs and are not available replacement replies. No language/source/Core/whole-agent ratio follows.')
        save()
    except BaseException as error:
        report.update(status='failed',first_failure=dict(type=type(error).__name__,message=str(error)));save();raise


if __name__=='__main__':main()
