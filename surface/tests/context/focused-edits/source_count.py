#!/usr/bin/env python3
"""Count frozen complete authored units; no language/provider execution."""
import argparse
import hashlib
import importlib.metadata
import json
from pathlib import Path
import re
import stat
import subprocess
import sys

sys.dont_write_bytecode=True
ROOT=next(p for p in Path(__file__).resolve().parents if (p/'surface/AGENTS.md').is_file())
HERE='surface/tests/context/focused-edits/'
PUBLIC=HERE+'source_count.py'
SOURCE='6a7f3830568132c2a3f2b62048d32d1a43cfe4a6'
PLAN='883c45a7edcd1c9130f96296528a78725d10c8a4'
CORE='c3536d893cb593494159e5b76d5b5329f6f5a9f2'
RUNTIME='bc47d6de5849b16c0bd3bdfdb6d664113cb440a1'
LIMITS=('Raw complete authored-source screen over six informed tasks/twelve editions. '
    'Source programs are compared with independently handwritten Core, never generated Core. '
    'No model/provider evaluation, admission/runtime replay, static-guarantee parity or task-cost claim. '
    'Repeated baseline bytes and unchanged E02 Core are reuse, not independent algorithms. '
    'C-2S is a source-token margin only; it cannot establish minimum2x whole-agent efficiency.')


def need(value,message):
    if not value:raise ValueError(message)


def blob(raw):return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()


def decode(raw):
    def pairs(rows):
        value={}
        for key,item in rows:
            need(key not in value,'duplicate JSON key');value[key]=item
        return value
    def bad(_):raise ValueError('nonfinite JSON')
    return json.loads(raw,object_pairs_hook=pairs,parse_constant=bad)


def regular(path):
    info=path.lstat();need(path.resolve()==path and stat.S_ISREG(info.st_mode),'noncanonical/nonregular source')
    raw=path.read_bytes();after=path.lstat()
    fields=lambda s:(s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns,s.st_mode)
    need(fields(info)==fields(after),'input changed during read');return raw,fields(info)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--source-revision',required=True)
    p.add_argument('--runtime-root',type=Path,default=ROOT/'docs/research/results/surface-custody-context/focused-edited-runtime/raw/normal/run')
    p.add_argument('--output',type=Path,required=True)
    args=p.parse_args();out=args.output.absolute();evidence=args.runtime_root.absolute()
    need(out.resolve()==out and not out.exists() and not out.is_relative_to(evidence),'fresh separate canonical output required')
    need(evidence.resolve()==evidence and evidence.is_dir(),'canonical restored runtime required')
    out.mkdir(mode=0o700)
    report=dict(schema='focused-edited-authored-source-screen/1',status='running',source_revision=args.source_revision,
        Source_cases=SOURCE,Source_plan=PLAN,Core_packet=CORE,argv=sys.argv,python_optimize=sys.flags.optimize,
        source_objects=[],units=[],comparisons=[],before_after=[],first_failure=None,limits=LIMITS,
        changed_body_cost=dict(status='omitted',reason='No shared public exact Core/Surface body extractor is used. Whole authored units are counted; no new parser or compiler imports.'),
        excluded_engineering=dict(counted=False,items=['physical observer/adapter SDK','typed Result2 transport',
            'compiler/build/query tools','runtime/editor/facts qualification receivers and raw evidence'],
            boundary='Shared qualification engineering is reported separately from this raw-source input. Any actual agent-facing schema, retrieval, teaching, observer or SDK material must be charged in a later task comparison.'))
    watched={};cache={}
    def save():
        temporary=out/'report.next.json'
        with temporary.open('x') as stream:
            json.dump(report,stream,indent=2,sort_keys=True,allow_nan=False);stream.write('\n')
        temporary.replace(out/'report.json')
    def git(*argv):
        need(argv[0] in ('show','rev-parse','status'),'read-only Git only')
        result=subprocess.run(['git',*argv],cwd=ROOT,capture_output=True,timeout=60)
        need(result.returncode==0 and not result.stderr,'Git source read failed');return result.stdout
    def retain(path,raw):
        path.parent.mkdir(mode=0o700,parents=True,exist_ok=True)
        with path.open('xb') as stream:stream.write(raw)
    def frozen(pin,path,expected=None):
        key=(pin,path)
        if key in cache:return cache[key]
        raw=git('show',pin+':'+path)
        if expected is not None:need(blob(raw)==expected,'wrong frozen Git object: '+path)
        retain(out/'inputs'/pin/path,raw);cache[key]=raw
        report['source_objects'].append(dict(git=pin,path=path,blob=blob(raw),bytes=len(raw)));return raw
    def observed(path):
        raw,identity=regular(path);watched[path]=(raw,identity);return raw
    def guard():
        need(git('rev-parse','HEAD').decode().strip()==args.source_revision,'HEAD changed')
        need(git('status','--porcelain','--untracked-files=normal')==b'','dirty producing checkout')
        for path,(raw,identity) in watched.items():
            actual,current=regular(path);need(actual==raw and current==identity,'restored counted input changed')
    save()
    try:
        need(Path(__file__).resolve()==ROOT/PUBLIC,'promote/commit reviewed count script first')
        need(re.fullmatch('[0-9a-f]{40}',args.source_revision),'full producing revision required')
        guard();need(frozen(args.source_revision,PUBLIC)==Path(__file__).read_bytes(),'executing accounting source differs')
        packet=decode(frozen(SOURCE,HERE+'cases.json','1fa1e9faa0b865c57f7440c22649c31ccf6c75df'))
        plan=decode(frozen(PLAN,HERE+'runtime-plan.json','b71ccebf646f106a0620b2b718078277cf99dc12'))
        need([plan['Source_packet_revision'],plan['Core_packet_revision']]==[SOURCE,CORE],'wrong frozen plan origin')
        row=packet['provider'];provider=frozen(row['git'],row['path'],row['blob'])
        need(not any(line.split()[:1]==[b'import'] for line in provider.splitlines()),'unbound provider import')
        manifest=decode(frozen(CORE,HERE+'core-controls/manifest.json','f2e9423a6cdef091251176f9bc82795e10fda621'))
        inventory=decode(frozen(CORE,HERE+'core-controls/materialized.json','7865c8383e6ac7fed074c9a1e2c74034c03c054c'))
        need(frozen(CORE,HERE+'core-controls/provider.vive','aa3cdb92e5f1d93ce57dcd991b9fdff7f07fb614')==provider,'different typed provider closure')
        runtime_raw=observed(evidence/'report.json');runtime=decode(runtime_raw)
        need([runtime[k] for k in ('source_revision','status','first_failure','failures','remaining_outputs')]==
             [RUNTIME,'passed-focused-edited19-Source-Core-Reference-native',None,[],[]],'completed historical runtime prerequisite absent')
        report['runtime_input']=dict(path=str(evidence),report_blob=blob(runtime_raw),actual_Core=runtime['actual_core_tools_built_from'],
            purpose='Byte-identity link to already qualified authored inputs only; this script does not repeat the full saved audit or any runtime.')
        core_cases={c['id']:c for c in manifest['cases']};core_rows={(r['case'],r['kind']):r for r in inventory['units']}
        source_rows={(r['case'],r['edition']):r for r in plan['Source_units']}
        ids=[c['id'] for c in packet['cases']]
        need(len(ids)==6 and len(set(ids))==6 and set(ids)==set(core_cases),'different six-case authored cohorts')
        need(len(source_rows)==12 and len(core_rows)==15,'changed mechanical unit inventories')
        materialized=[]
        for case in packet['cases']:
            for edition in ('before','after'):
                key=(case['id'],edition)
                surface=observed(evidence/'Source'/case['id']/(edition+'.vive'))
                core=observed(evidence/'Core'/case['id']/(edition+'.vive'))
                for language,raw,expected in [
                    ('Surface',surface,source_rows[key]),('Core',core,core_rows[key])]:
                    need([len(raw),blob(raw)]==[expected['bytes'],expected['blob']],'authored unit differs from independent materialized record')
                    retain(out/'units'/language/case['id']/(edition+'.vive'),raw)
                need(observed(evidence/'Core'/case['id']/'provider.vive')==provider,'restored Core declaring provider differs')
                materialized.append((case['id'],edition,surface,core))
        need(observed(evidence/'provider.vive')==provider,'restored Source declaring provider differs')
        need(len(materialized)==12,'missing before/after pairs');retain(out/'provider.vive',provider)
        need(importlib.metadata.version('tiktoken')=='0.12.0','tiktoken0.12.0 required')
        import tiktoken
        import tiktoken.load as token_load
        old_read=token_load.read_file
        def no_network(*_args,**_kwargs):raise ValueError('offline tokenizer cache miss')
        token_load.read_file=no_network
        try:encodings={name:tiktoken.get_encoding(name) for name in ('cl100k_base','o200k_base')}
        finally:token_load.read_file=old_read
        report['tokenizer']=dict(package='tiktoken',version='0.12.0',encodings=list(encodings),
            network='forbidden on cache miss',special_tokens='ordinary text; disallowed_special=()')
        report['closure_frame']='Exact program bytes, then one additional LF, then exact provider bytes. No path/filename envelope. Count the combined frame directly; component token counts are nonadditive.'
        def counts(raw):return dict(utf8_bytes=len(raw),blob=blob(raw),**{name:len(enc.encode(raw.decode('utf-8'),disallowed_special=())) for name,enc in encodings.items()})
        report['provider_only']=counts(provider)
        for case,edition,surface,core in materialized:
            unit=dict(case=case,edition=edition,Surface=dict(program_only=counts(surface),with_provider=counts(surface+b'\n'+provider)),
                Core=dict(program_only=counts(core),with_provider=counts(core+b'\n'+provider)))
            report['units'].append(unit)
            for scope in ('program_only','with_provider'):
                for encoding in encodings:
                    s,c=unit['Surface'][scope][encoding],unit['Core'][scope][encoding]
                    report['comparisons'].append(dict(case=case,edition=edition,scope=scope,encoding=encoding,
                        Surface=s,Core=c,Surface_over_Core=s/c,C_minus_2S=c-2*s,
                        source_screen_at_most_half=s*2<=c))
        for case in ids:
            for scope in ('program_only','with_provider'):
                for encoding in encodings:
                    pair=[r for r in report['comparisons'] if r['case']==case and r['scope']==scope and r['encoding']==encoding]
                    need([r['edition'] for r in pair]==['before','after'],'missing paired comparison')
                    report['before_after'].append(dict(case=case,scope=scope,encoding=encoding,
                        before=pair[0],after=pair[1],Surface_token_delta=pair[1]['Surface']-pair[0]['Surface'],
                        Core_token_delta=pair[1]['Core']-pair[0]['Core']))
        groups={}
        for unit in report['units']:
            for language in ('Surface','Core'):
                groups.setdefault(language+':'+unit[language]['program_only']['blob'],[]).append(unit['case']+':'+unit['edition'])
        report['reused_program_objects']={key:value for key,value in groups.items() if len(value)>1}
        report['Core_static_guarantee_gaps']=manifest['guarantee_limits']
        guard();need([len(report[k]) for k in ('units','comparisons','before_after')]==[12,48,24],'incomplete source accounting')
        header='case\tedition\tscope\tencoding\tSurface\tCore\tSurface/Core\tC-2S\n'
        table=header+''.join('\t'.join(str(r[k]) for k in ('case','edition','scope','encoding','Surface','Core','Surface_over_Core','C_minus_2S'))+'\n' for r in report['comparisons'])
        retain(out/'summary.tsv',table.encode())
        report.update(status='passed-frozen-focused-edit-source-screen',interpretation='Source-token observations only. Engineering, schema/teaching/context/retrieval/failures/repairs/verification and actual task work are not scored; no source-guarantee or whole-agent comparison is qualified.')
        save();print(report['status']);return 0
    except BaseException as error:
        report.update(status='failed-source-screen',first_failure=dict(type=type(error).__name__,message=str(error)));save();raise


if __name__=='__main__':raise SystemExit(main())
