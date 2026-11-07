"""Eight additive static owner checks; no native execution or tool rebuild."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import time

sys.dont_write_bytecode = True
ROOT = next(p for p in Path(__file__).resolve().parents if (p/'surface/AGENTS.md').is_file())
HERE = 'surface/tests/context/scoped-recovery/owner-misuse/'
FREEZE = 'f3e0be2f46b2125b4f124d0ebb1b90913e265ba9'
APPROVAL = '82309b561a213af02744c0fa1cb379186d00dbb1'
INTAKE = '7b33caca835a4dd42c58e4c384dbdfc2f7f81222'
BUILD = 'fbc5e80fc795024f12d9307a948958c1de44eb11'
CORE_TREE = 'df85702d674e12560e51cd8d0bc0000deaf414a5'
COMPILER_TREE = '2952ec757b32dd4400be848c45574ddafba72345'
HELPER = 'ce8f679340fcfc4578ff39afe102248c9376bd9c'
SOURCE_ACTOR = 'surface/tests/pattern-scope-composition/replay.py'


def need(value, message):
    if not value:
        raise ValueError(message)


def blob(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()


def same(a, b):
    need(type(a) is type(b), 'exact value type differs')
    if isinstance(b, dict):
        need(a.keys() == b.keys(), 'record fields differ')
        for k,v in b.items():
            same(a[k],v)
    elif isinstance(b,list):
        need(len(a) == len(b), 'list length differs')
        for x,y in zip(a,b):
            same(x,y)
    else:
        need(a == b, 'record value differs: '+repr((a,b)))


def git(*args):
    r = subprocess.run(['git',*args],cwd=ROOT,capture_output=True,timeout=60)
    need(r.returncode == 0 and not r.stderr,'read-only Git failed')
    return r.stdout


def identity(path):
    s=path.stat()
    return [s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns,s.st_mode]


def link_identity(path):
    s=path.lstat()
    return [s.st_dev,s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns,s.st_mode]


def regular(path):
    need(path==path.resolve() and path.is_file() and not path.is_symlink(),'noncanonical regular file required')
    before=identity(path);raw=path.read_bytes();same(identity(path),before)
    need(len(raw)==before[2],'partial file read')
    return raw


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--source-revision',required=True)
    p.add_argument('--artifacts',type=Path,required=True)
    a=p.parse_args();out=a.artifacts.absolute()
    need(out==out.resolve() and out.is_relative_to(ROOT/'.local/object-model-research')
         and not out.exists() and not out.is_symlink(),'fresh owned artifacts required')
    need(Path(__file__).resolve()==ROOT/HERE/'check.py','promote/review driver before execution')
    out.mkdir(mode=0o700)
    report=dict(schema='scoped-recovery-owner-admission/1',status='preparing',producer=a.source_revision,
                commands=[],inputs=[],first_failure=None,failures=[],Reference=0,native=0,builds=0)
    protected={};tools=[];namespaces={};python=None
    def save():
        temp=out/'report.tmp';temp.write_text(json.dumps(report,indent=2)+'\n');temp.replace(out/'report.json')
    def fixed(rev,path):
        raw=git('show',rev+':'+path);target=ROOT/path;same(regular(target),raw)
        protected[target]=raw;report['inputs'].append(dict(git=rev,path=path,bytes=len(raw),blob=blob(raw)))
        return raw
    def guard(full=False):
        same(git('rev-parse','HEAD').decode().strip(),a.source_revision)
        same(git('rev-parse','HEAD:core').decode().strip(),CORE_TREE)
        same(git('rev-parse','HEAD:surface/compiler').decode().strip(),COMPILER_TREE)
        same(git('status','--porcelain','--untracked-files=normal'),b'')
        for path,raw in protected.items():same(regular(path),raw)
        for base,names in namespaces.items():same([str(p) for p in sorted(base.rglob('*'))],names)
        for row in tools:
            path=Path(row['path']);same(identity(path),row['identity'])
            if full:
                raw=regular(path);same(len(raw),row['bytes']);same(blob(raw),row['blob'])
        if python is not None:
            logical=Path(python['logical']);actual=Path(python['canonical'])
            same(str(logical.resolve(strict=True)),str(actual));same(link_identity(logical),python['logical_identity'])
            same(identity(actual),python['identity'])
            if full:
                raw=regular(actual);same(len(raw),python['bytes']);same(blob(raw),python['blob'])
    save()
    try:
        guard()
        fixed(a.source_revision,HERE+'check.py');fixed(a.source_revision,HERE+'GATE.md')
        cases=json.loads(fixed(FREEZE,HERE+'cases.json'))
        manifest=json.loads(fixed(FREEZE,HERE+'MANIFEST.json'))
        for row in manifest['files']:
            raw=fixed(FREEZE,HERE+row['path']);same(len(raw),row['bytes']);same(blob(raw),row['blob'])
        approval=json.loads(fixed(APPROVAL,'surface/tests/pattern-in-scope/build-approval.json'))['build']
        same([approval['revision'],approval['core_tree']],[BUILD,CORE_TREE]);tools=approval['tool_artifacts']
        intake_raw=fixed(INTAKE,'surface/tests/pattern-in-scope/core-intake.json');intake=json.loads(intake_raw)
        same([intake[k] for k in ('schema','actual_build_revision','actual_build_core_tree','reviewed_core_tree','changed_paths')],
             ['pattern-in-scope-Core-source-correspondence/1',BUILD,CORE_TREE,CORE_TREE,[]])
        logical=Path(sys.executable);actual=logical.resolve(strict=True);raw=regular(actual)
        python=dict(logical=str(logical),canonical=str(actual),logical_identity=link_identity(logical),
                    identity=identity(actual),bytes=len(raw),blob=blob(raw))
        report.update(Python=python,intake=dict(git=INTAKE,blob=blob(intake_raw)),
                      trust='Ordinary Python/stdlib, compiled Lean installation and OS remain trusted; no captured loader or artifact-to-source proof.')
        fixed(HELPER,SOURCE_ACTOR);fixed(HELPER,'surface/tests/resources/count-iteration/runtime.py')
        process_path=ROOT/'surface/tests/cross_layer/processes.py'
        process_raw=fixed(HELPER,process_path.relative_to(ROOT).as_posix())
        process_spec=importlib.util.spec_from_file_location('_owner_admission_process',process_path)
        process=importlib.util.module_from_spec(process_spec)
        exec(compile(process_raw,str(process_path),'exec',dont_inherit=True),process.__dict__)
        for base in ('surface/compiler','surface/tools'):
            namespace=ROOT/base;namespaces[namespace]=[str(p) for p in sorted(namespace.rglob('*'))]
            for path in sorted(namespace.rglob('*')):
                need(not path.is_symlink(),'redirected Source namespace')
                if path.is_file():protected[path]=regular(path)
        for item in cases['controls']:
            anchor=item['expected'].get('anchor',item['expected'].get('source_anchor'))
            line=(ROOT/HERE/item['source']).read_text().splitlines()[anchor['line']-1]
            same(line,anchor['line_text']);same(line[anchor['column']-1],anchor['token'])
        expected=json.loads(fixed(a.source_revision,'surface/tests/context/scoped-recovery/core-controls/expected-interfaces.json'))['interfaces']['main']
        expected['procedures']=[r for r in expected['procedures'] if r['name'] not in ('run','fallback_trap')]
        provider=ROOT/HERE/'provider.vive';snapshot=out/'provider-snapshot.json'
        vive=ROOT/'core/.lake/build/bin/vive';declarations=ROOT/'core/.lake/build/bin/declarations'
        env=approval['environment'];plan=[]
        def add(label,kind,argv,**extra):plan.append(dict(label=label,kind=kind,argv=list(map(str,argv)),cwd=str(ROOT),environment=env,**extra))
        add('provider-check','check',[vive,'check',provider],procedures=6)
        add('provider-snapshot','snapshot',[declarations,'--snapshot',provider])
        for mode in (0,1):
            for form,name in [('positive','positive-source.vive'),('negative','source-take-twice.vive')]:
                evidence=out/('mode-'+str(mode)+'-'+form+'.json')
                add('Source-'+str(mode)+'-'+form,'Source',[sys.executable,*(['-O'] if mode else []),'-B',ROOT/SOURCE_ACTOR,'--_source','check',ROOT/HERE/name,provider,snapshot,'--expect-optimize',str(mode),'--mode-evidence',evidence],mode=mode,form=form,evidence=str(evidence))
        add('Core-positive','check',[vive,'check',ROOT/HERE/'positive-core.vive'],procedures=11)
        add('Core-negative','Core-negative',[vive,'check',ROOT/HERE/'core-take-twice.vive'])
        same(len(plan),8);report.update(status='running',plan=plan,actual_build=BUILD,Core_tree=CORE_TREE)
        guard(full=True);save()
        for spec in plan:
            guard();actor={**spec,'outcome':'attempted','validated':False};report['commands'].append(actor);save()
            start=time.monotonic()
            folder=out/spec['label'];folder.mkdir()
            try:
                r=process.run_process(spec['argv'],cwd=ROOT,env=env,timeout=180,binary=True)
            except BaseException as error:
                for channel in ('stdout','stderr'):
                    raw=getattr(error,channel,b'') or b''
                    need(type(raw) is bytes,'binary process diagnostics required')
                    (folder/(channel+'.bin')).write_bytes(raw)
                    actor[channel]=dict(path=spec['label']+'/'+channel+'.bin',bytes=len(raw),blob=blob(raw))
                actor.update(outcome=type(error).__name__,elapsed=time.monotonic()-start);save();raise
            for channel,raw in [('stdout',r.stdout),('stderr',r.stderr)]:
                (folder/(channel+'.bin')).write_bytes(raw);actor[channel]=dict(path=spec['label']+'/'+channel+'.bin',bytes=len(raw),blob=blob(raw))
            actor.update(outcome='completed',returncode=r.returncode,elapsed=time.monotonic()-start);save()
            kind=spec['kind']
            if kind=='check':same(r.returncode,0);same(r.stderr,b'');same(r.stdout,('checked '+str(spec['procedures'])+' procedures\n').encode())
            elif kind=='snapshot':
                same(r.returncode,0);same(r.stderr,b'')
                same(json.loads(r.stdout),dict(version=1,entry=str(provider),sources=[[str(provider),provider.read_text()]],interface=expected))
                snapshot.write_bytes(r.stdout);protected[snapshot]=r.stdout
            elif kind=='Core-negative':
                same(r.returncode,1);same(r.stdout,b'')
                need(cases['controls'][1]['expected']['message_contains'].encode() in r.stderr,'wrong Core rejection cause')
            else:
                evidence=Path(spec['evidence']);mode=json.loads(regular(evidence))
                same(mode,dict(optimization=spec['mode'],expected=spec['mode'],interpreter=sys.executable,dont_write_bytecode=True,compiler_modules_loaded=[]));protected[evidence]=regular(evidence)
                if spec['form']=='positive':
                    same(r.returncode,0);same(r.stderr,b'')
                    same(json.loads(r.stdout),dict(status='checked',ownership_validated=True,profile='scalar-0',functions=6,core_admission='not-run',experimental_word_outcomes=False))
                else:
                    same(r.returncode,2);same(r.stdout,b'');value=json.loads(r.stderr)
                    same(set(value),{'status','diagnostic','token_text'});same(value['status'],'rejected');same(value['token_text'],'h')
                    diag=value['diagnostic'];wanted=cases['controls'][0]['expected'];same(diag['code'],wanted['code']);same(diag['message'],wanted['message']);same([diag['line'],diag['column']],[wanted['anchor']['line'],wanted['anchor']['column']])
                    need(set(diag)<=set(('code','message','line','column','source')),'unknown diagnostic fields')
                    if 'source' in diag:same(diag['source'],'source-take-twice.vive')
            actor['validated']=True;guard();save()
        guard(full=True);same(len(report['commands']),8)
        report.update(status='passed-additive-owner-admission',validated=8,Source_positives=2,Source_refusals=2,Core_positive=1,Core_refusal=1);save()
    except BaseException as error:
        report.update(status='failed-additive-owner-admission',first_failure=dict(type=type(error).__name__,message=str(error)))
        report['failures'].append(report['first_failure']);save();raise


if __name__=='__main__':main()
