"""Offline diagnostic formatting study of one retained historical basic cohort."""
import argparse
from copy import deepcopy
import importlib.metadata
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import types
sys.dont_write_bytecode = True

ROOT = next(p for p in Path(__file__).resolve().parents if (p/'AGENTS.md').is_file() and (p/'surface/vive').is_file())
HERE = 'surface/tests/context/custody-format/'
CHECK = 'surface/tests/context/captured-bridge/'
ORIGINAL = 'eff28c08313aff05e133bcaa17e673047f3c84f8'
FREEZE = 'aee3e3790d26a8841af0f2dcc642bf3a7185057e'
STYLES = {'compact':'compact', 'expanded_wrapper':'expanded', 'auto':'auto'}


def need(value, message):
    if not value: raise RuntimeError(message)


def wire(value):
    return json.dumps(value,sort_keys=True,separators=(',',':'),ensure_ascii=False,allow_nan=False).encode('utf-8')+b'\n'


def same(actual, expected, message):
    need(wire(actual)==wire(expected),message)


def write(path, value):
    path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(wire(value))


def git(*args):
    result=subprocess.run(['git',*args],cwd=ROOT,capture_output=True,check=True)
    need(not result.stderr,'Git source read wrote stderr');return result.stdout


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('evidence','output'):parser.add_argument('--'+name,type=Path,required=True)
    parser.add_argument('--from-study',action='store_true',help='read the preserved inputs inside an earlier formatter study')
    parser.add_argument('--source-revision',required=True);args=parser.parse_args()
    evidence=args.evidence.resolve(strict=True);out=args.output.absolute()
    need(out.resolve()==out and not out.exists(),'use a new canonical output directory');out.mkdir(mode=0o700)
    report=dict(status='running',source_revision=args.source_revision,input_producing_revision=ORIGINAL,
        evidence=str(evidence),argv=sys.argv,python=sys.executable,
        driver_python_mode=sys.flags.optimize,actors=[],corruptions=[],first_failure=None,
        classification='DIAGNOSTIC complete old debug replies; existing22 states are not new holdouts',
        unmeasured=['external schema/teaching','retrieval/cache misses','verification/repair/failed tasks','codec CPU','equal Core/full-source/full-agent costs'],
        nonclaims='No production response, minimum2x, token-efficiency win, speed, size, native proof, public CLI/basis/captured profile or edit authority.')
    def save():write(out/'report.json',report)
    guarded=[HERE,'surface/tools/custody_format.py',CHECK+'check.py',CHECK+'installation.py',CHECK+'integrity.py',CHECK+'oracle.json']
    def guard():
        need(re.fullmatch('[0-9a-f]{40}',args.source_revision) is not None,'use full producing revision')
        need(git('rev-parse','HEAD').decode().strip()==args.source_revision,'HEAD changed')
        need(not git('status','--porcelain','--',*guarded),'dirty formatter/receiver source')
    save()
    try:
        need(Path(__file__).resolve()==ROOT/HERE/'qualify.py','promote and commit this receiver before execution')
        guard();source_dir=out/'used-source';source_dir.mkdir()
        for path in [HERE+'qualify.py','surface/tools/custody_format.py',CHECK+'check.py',CHECK+'installation.py',CHECK+'integrity.py']:
            raw=git('show',args.source_revision+':'+path)
            need((ROOT/path).read_bytes()==raw,'working source differs from producing Git object')
            target=source_dir/path;target.parent.mkdir(parents=True,exist_ok=True);target.write_bytes(raw)
        (source_dir/'manual-examples.json').write_bytes(git('show','7c3232850:'+HERE+'examples.json'))
        report['manual_fixture_revision']=git('rev-parse','7c3232850').decode().strip()
        def load_source(name,path):
            need(name not in sys.modules,'receiver module already loaded')
            module=types.ModuleType(name);module.__file__=str(ROOT/path);sys.modules[name]=module
            exec(compile((source_dir/path).read_bytes(),module.__file__,'exec',dont_inherit=True,optimize=sys.flags.optimize),module.__dict__)
            return module
        install=load_source('installation',CHECK+'installation.py')
        load_source('integrity',CHECK+'integrity.py');receiver=load_source('check',CHECK+'check.py')
        verify_facts,scenarios,blob=receiver.verify_facts,receiver.scenarios,install.blob
        codec=load_source('qualified_custody_format','surface/tools/custody_format.py')
        need(importlib.metadata.version('tiktoken')=='0.12.0','use pinned tiktoken0.12.0')
        import tiktoken
        import tiktoken.load as token_load
        original_reader=token_load.read_file
        def offline_only(*a,**kw):raise RuntimeError('offline tokenizer cache miss; prepare cached encodings separately')
        token_load.read_file=offline_only
        try:encodings={name:tiktoken.get_encoding(name) for name in ('cl100k_base','o200k_base')}
        finally:token_load.read_file=original_reader
        report['tokenizer']=dict(package='tiktoken',version='0.12.0',encodings=list(encodings),special_tokens='ordinary text; disallowed_special=()',network='forbidden on cache miss')
        def cost(raw):
            return dict(utf8_bytes=len(raw),**{name:len(enc.encode(raw.decode('utf-8'),disallowed_special=())) for name,enc in encodings.items()})
        report_path=evidence/('original-report.json' if args.from_study else 'report.json')
        manifest_path=evidence/('original-installation.json' if args.from_study else 'installation/manifest.json')
        actor_root=evidence/'actors' if args.from_study else evidence
        original_report=json.loads(report_path.read_bytes())
        metadata=json.loads(manifest_path.read_bytes())
        same((original_report['status'],original_report['source_revision']),('passed-real-captured-bridge-basic',ORIGINAL),'wrong original qualification')
        same(metadata,original_report['installation'],'original installation metadata differs')
        same(metadata['producing_revision'],ORIGINAL,'wrong historical captured source')
        bridge_raw=git('show',FREEZE+':'+CHECK+'oracle.json');bridge=json.loads(bridge_raw)
        ref=bridge['source_oracle'];source_raw=git('show',ref['git']+':'+ref['path']);oracle=json.loads(source_raw)
        need(blob(source_raw)==ref['blob']=='3857e3ecd3d5bc88ff81efbd748c2cdad16d137f','wrong frozen Source oracle')
        for name,raw in [('bridge-oracle.json',bridge_raw),('source-oracle.json',source_raw)]:
            need((evidence/name).read_bytes()==raw,'retained oracle differs');(out/name).write_bytes(raw)
        for kind in ('ordinary','retained'):
            expected_provider=git('show','80f26bfb8033e367f12ff4247b03d3bd09d3458b:'+bridge['providers'][kind])
            need((evidence/(kind+'.vive')).read_bytes()==expected_provider,'retained provider input differs from frozen source')
            (out/(kind+'.vive')).write_bytes(expected_provider)
        shutil.copy2(report_path,out/'original-report.json');shutil.copy2(manifest_path,out/'original-installation.json')
        plans=scenarios(oracle,bridge);actors=original_report['actors']
        same([a['label'] for a in actors],[p[0] for p in plans],'wrong original45 actor inventory')
        need(len(actors)==45 and all(a.get('validated') is True for a in actors),'incomplete original receiver')
        positives={};all_totals={name:dict(utf8_bytes=0,cl100k_base=0,o200k_base=0) for name in ('original_unwrapped',*STYLES)}
        positive_totals=deepcopy(all_totals);input_modes=set()
        for actor,plan in zip(actors,plans):
            guard();label,provider,lines,selected,extra,expected=plan;source=actor_root/label;dest=out/'actors'/label;dest.mkdir(parents=True)
            for name in ('request.json','process.json','stdout.bin','stderr.bin'):shutil.copy2(source/name,dest/name)
            expected_source=('\n'.join(lines)+'\n').encode('utf-8')
            need((source/'client.vive').read_bytes()==expected_source,'retained Source differs from independent scenario')
            (dest/'client.vive').write_bytes(expected_source)
            process=json.loads((source/'process.json').read_bytes());request=json.loads((source/'request.json').read_bytes())
            same(process,{k:v for k,v in actor.items() if k!='validated'},'actor/process record differs')
            need(process['returncode']==0 and process['outcome']=='completed' and not (source/'stderr.bin').read_bytes(),'original process failed')
            same(request['selection'],selected,'offered selection differs from frozen scenario')
            raw=(source/'stdout.bin').read_bytes();need(raw.endswith(b'\n') and raw.count(b'\n')==1 and len(raw)<=16384,'original complete frame invalid')
            reply=json.loads(raw);same((reply['status'],reply['installation'],reply['configured_members']),('ok',metadata['installation'],38),'wrong original installation')
            mode=reply['runtime']['optimize'];need(type(mode) is int and mode in (0,1),'wrong original interpreter mode')
            input_modes.add(mode);result=reply['result'];positive=expected[0]=='ok'
            same(result['core_admission'],'not-run','original query became client admission')
            if positive:
                same(result['status'],'collected-internal-captured-bridge','original positive failed')
                need(result['public_basis'] is False,'original public authority changed')
                verify_facts(result['facts'],expected[1],oracle,request['source'])
            else:
                need(not {'facts','dependencies','descriptor'}.intersection(result),'original failure leaked facts')
                if expected[0]=='source':same((result['status'],result['diagnostic']['code']),('source-rejected',expected[1]),'wrong original Source refusal')
                else:same((result['status'],result['reason']),expected,'wrong original refusal')
            baseline=wire(reply);need(len(baseline)<=16384,'canonical original exceeds complete cap');(dest/'original_unwrapped.jsonl').write_bytes(baseline)
            metrics={'original_unwrapped':cost(baseline)}
            for name,style in STYLES.items():
                projected=deepcopy(reply)
                if positive:projected['result']['facts']=codec.encode(result['facts'],style=style)
                outer=deepcopy(projected);expected_outer=deepcopy(reply)
                if positive:outer['result'].pop('facts');expected_outer['result'].pop('facts')
                same(outer,expected_outer,'outer status/runtime/dependencies changed before decoding')
                projected_raw=wire(projected);need(len(projected_raw)<=16384,'formatted complete reply exceeds cap')
                (dest/(name+'.jsonl')).write_bytes(projected_raw);restored=deepcopy(projected)
                if positive:
                    restored['result']['facts']=codec.decode(projected['result']['facts'])
                    verify_facts(restored['result']['facts'],expected[1],oracle,request['source'])
                same(restored,reply,'complete restored reply differs; outer/dependency data lost')
                if not positive:need(projected_raw==baseline,'failure presentation changed')
                metrics[name]=cost(projected_raw)
                if positive and provider=='ordinary' and name=='compact':positives[expected[1]['id']]=(deepcopy(projected),deepcopy(reply),expected[1],request['source'])
            need(wire(reply)==baseline,'formatter mutated original input')
            for name,values in metrics.items():
                for key,value in values.items():
                    all_totals[name][key]+=value
                    if positive:positive_totals[name][key]+=value
            report['actors'].append(dict(label=label,positive=positive,complete_reply_counts=metrics));save()
        need(sum(a['positive'] for a in report['actors'])==22,'not both providers/all11 states')
        need(len(input_modes)==1 and next(iter(input_modes)) in (0,1),'mixed original interpreter modes')
        for case,change in [('A04',lambda r:r['result'].pop('dependencies')),
            ('A11',lambda r:r['result']['facts']['v']['trap_duty'].__setitem__(0,[0,'close_reader','owning-caller'])),
            ('A09',lambda r:r['result']['facts']['v'].__setitem__('loop',None)),
            ('A04',lambda r:r['result']['facts']['v'].__setitem__('live',[1])),
            ('A04',lambda r:r['result']['facts']['v']['domains'].pop('Count'))]:
            projected,original,state,source_name=deepcopy(positives[case]);change(projected)
            restored=deepcopy(projected);restored['result']['facts']=codec.decode(projected['result']['facts'])
            directory=out/'corruptions'/str(len(report['corruptions']));write(directory/'projected.json',projected);write(directory/'decoded.json',restored)
            try:
                verify_facts(restored['result']['facts'],state,oracle,source_name)
                same(restored,original,'whole-reply equality detects corruption')
            except RuntimeError as error:report['corruptions'].append(dict(case=case,detected_by_independent_receiver=True,reason=str(error)))
            else:raise RuntimeError('valid-shaped whole-reply corruption escaped independent verifier')
            save()
        guard();report.update(status='passed-offline-diagnostic-formatting-study',input_python_mode=next(iter(input_modes)),
            original_unwrapped_baseline=True,totals_all45=all_totals,totals_positive22=positive_totals,positive_replies=22,unchanged_failures=23,
            limits='Original states/provenance remain historical. Expanded wrapper is a separately reported representation, never the baseline. Five semantic/whole-reply controls are separate from malformed-codec methods; no Source checker, provider query or client execution.')
        save()
    except BaseException as error:
        report.update(status='failed',first_failure=dict(type=type(error).__name__,message=str(error)));save();raise


if __name__=='__main__':main()
