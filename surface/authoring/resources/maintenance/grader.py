"""Unrun internal E05 grader. Root must provide the reviewed prepared context.

No historical setup/main is called. This is not a public tool or a standalone
launcher; see README.md for the small preparation extraction still required.
"""
from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path
import stat

BUILD = 'ab2abe19561b66705c342876053edaedc9932f82'
TREE = 'aadd25d10ead975422d681ae5c2f12dcfaaf6209'
PROVIDER = 'aa3cdb92e5f1d93ce57dcd991b9fdff7f07fb614'
CASE = 'E05-retained-helper-error-zero'
IDS = ['E05-helper-retains-Err0','E05-caller-close-nine','E05-guard-before-helper']


def need(value, message):
    if not value: raise ValueError(message)


def blob(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()


def same(a,b,message):
    # JSON equality is type-sensitive for bool/int and int/float here.
    need(json.dumps(a,sort_keys=True,allow_nan=False)==json.dumps(b,sort_keys=True,allow_nan=False),message)


def snapshot_candidate(path):
    path=Path(path);s=path.lstat()
    need(path.is_absolute() and path.resolve()==path and stat.S_ISREG(s.st_mode) and
         s.st_uid==os.getuid() and s.st_nlink==1 and 0<s.st_size<=65536,
         'candidate must be canonical, owned, one-link regular UTF8 <=64KiB')
    raw=path.read_bytes();raw.decode('utf-8');t=path.lstat()
    ident=lambda x:[x.st_dev,x.st_ino,x.st_size,x.st_mtime_ns,x.st_ctime_ns,x.st_mode,x.st_uid,x.st_nlink]
    same(ident(t),ident(s),'candidate changed during snapshot')
    return dict(path=str(path),bytes=len(raw),blob=blob(raw),identity=ident(s))


class Rejected(Exception):
    def __init__(self,stage,detail): self.stage,self.detail=stage,detail;super().__init__(stage)


def grade_prepared(c, language, candidate, offered_snapshot):
    """Grade one arbitrary candidate against frozen E05 after answers.

    c is Root-created trusted host state, NEVER deserialized candidate authority.
    c.r is the stable recorder/retirement receiver with no old setup called.
    c.process is the real binary process helper; c.rt/c.focus/c.codec/c.abi,
    c.positive/c.adapter/c.contract are exact reviewed existing helpers.
    """
    need(language in ('surface','core'),'language must be surface/core')
    r=c.r;candidate=Path(candidate)
    need(candidate.is_relative_to(c.root/'.local'),'candidate escaped private task space')
    same(snapshot_candidate(candidate),offered_snapshot,'explicit candidate snapshot differs')
    same([c.build_revision,c.core_tree],[BUILD,TREE],'prepare actual ab2 tools; do not relabel63560')
    same(blob(c.provider.read_bytes()),PROVIDER,'not the actual frozen typed Reader')
    rows=[x for x in c.focus.literal_rows(c.packet,c.originals,c.codec)
          if x['case']==CASE and x['edition']=='after']
    same([x['id'] for x in rows],IDS,'not the three frozen E05 after histories')
    expected=[c.codec.reference_literal(row,'result') for row in rows]
    r.data.update(format='e05-arbitrary-candidate-grade/1',candidate=offered_snapshot,language=language,
        status='running',observations=[],candidate_refusal=None,
        limits='Three informed E05 literals only; O2+Reference. No static parity, heldout, public facts/edit authority or token acceptance.')
    stage='prepare';binary=r.out/'native-O2.bin';entry='surface_export' if language=='surface' else 'run'
    core=r.out/'candidate-core.vive' if language=='surface' else candidate
    r.data['profile']=dict(emitter='inline' if language=='surface' else 'direct-Core',native=['O2'],
        Reference='raw-leaf-only projections',inputs=1,outputs=2,REPORT_padding=1)

    copied_snapshot=None
    def guard(label):
        r.guard(label);same(snapshot_candidate(candidate),offered_snapshot,'candidate snapshot stale')
        if copied_snapshot is not None:same(snapshot_candidate(r.out/'submitted.vive'),copied_snapshot,'retained submission changed')
        same(blob(c.provider.read_bytes()),PROVIDER,'declaring provider changed')
    def keep(path,text,role): r.retain(path,text,role=role);return path
    def run(label,argv,kind='check',timeout=120):
        nonlocal stage
        stage=label;guard('before:'+label)
        record=dict(label=label,kind=kind,argv=list(map(str,argv)),cwd=str(c.root/'core'),
                    environment=c.environment,timeout=timeout,outcome='attempted')
        record['launcher_argv']=[c.tools['python'],'-B',str(c.root/c.focus.POSITIVE),'--_exec',*record['argv']]
        r.data['commands'].append(record);r.save()
        if kind=='build':
            need(not binary.exists() and not binary.is_symlink(),'preexisting native output');r.owned.append(binary)
        try:
            done=c.process.run_process(record['launcher_argv'],cwd=c.root/'core',env=c.environment,
                                       timeout=timeout,binary=True)
        except BaseException as error:
            record['outcome']=type(error).__name__
            for name in ('stdout','stderr'):
                raw=getattr(error,name,b'') or b'';path=r.out/'streams'/label/(name+'.bin')
                path.parent.mkdir(parents=True,exist_ok=True)
                with path.open('xb') as stream:stream.write(raw)
                record[name]=dict(path=str(path),blob=blob(raw),bytes=len(raw))
            r.save();raise
        finally:
            if kind=='build' and binary.exists():r.binary_facts[binary]=r.binary_identity(binary)
        record.update(outcome='completed',returncode=done.returncode)
        for name,raw in [('stdout',done.stdout),('stderr',done.stderr)]:
            path=r.out/'streams'/label/(name+'.bin');path.parent.mkdir(parents=True,exist_ok=True)
            with path.open('xb') as stream:stream.write(raw)
            record[name]=dict(path=str(path),blob=blob(raw),bytes=len(raw))
        r.save();guard('after:'+label);return done
    def success(done,label):
        need(done.returncode==0 and not done.stderr,'target/process failure, not modeled Trap: '+label)
        return done.stdout.decode('utf-8')
    def checked(path,label,candidate_check=False):
        done=run(label,[c.core/'vive','check',path])
        if done.returncode:
            need(type(done.returncode) is int and done.returncode==1 and done.stderr and not done.stdout,
                 'Core process failed outside admission refusal')
            detail=done.stderr.decode('utf-8')
            if candidate_check:raise Rejected(label,dict(category='Core-admission',stderr=detail))
            raise ValueError('fixed provider/projection admission failed: '+label+': '+detail)
        need(success(done,label).startswith('checked '),'missing actual Core check')
    def snapshot(path,label,source_text,provider_path,provider_text,style):
        value=c.rt.decode(success(run(label,[c.core/'declarations','--snapshot',path]),label))
        same(sorted(value),['entry','interface','sources','version'],'partial/extra snapshot fields')
        sources=[[str(path),source_text]] if path==provider_path else [[str(path),source_text],[str(provider_path),provider_text]]
        same({k:value[k] for k in ('version','entry','sources')},dict(version=1,entry=str(path),sources=sources),
             'candidate/provider closure differs from admitted bounded dependency set')
        want=c.contract.expected_interface()
        if style=='provider':want['procedures']=want['procedures'][2:]
        elif style=='inline':
            want=c.focus.interface_literal(c.contract,'inline')
            c.codec.check_core_abi(value['interface'],1)
            c.abi.check_abi(value['interface'],dict(style='inline',rows=rows,outputs=2))
            # Compiler-generated Surface register names may vary with valid bodies.
            # Preserve all other fields and every raw snapshot; no semantic field is dropped.
            actual=value['interface']['procedures'][0]['formals']
            for formal,observed in zip(want['procedures'][0]['formals'],actual):formal['name']=observed['name']
        try:same(value['interface'],want,'complete public API/custody/val metadata differs')
        except ValueError as error:
            if style=='Core':raise Rejected(label,dict(category='public-Core-contract-changed')) from error
            raise
        return value
    try:
        guard('initial');provider_text=c.provider.read_bytes().decode('utf-8')
        submitted=r.out/'submitted.vive';raw=candidate.read_bytes()
        same([len(raw),blob(raw)],[offered_snapshot['bytes'],offered_snapshot['blob']],'submitted bytes differ from snapshot')
        with submitted.open('xb') as stream:stream.write(raw)
        submitted.chmod(0o640);copied_snapshot=snapshot_candidate(submitted)
        r.data['submitted_source']=copied_snapshot;r.save()
        keep(r.out/'candidate-snapshot.json',json.dumps(offered_snapshot,sort_keys=True)+'\n','explicit-input-snapshot')
        checked(c.provider,'provider-check')
        snapshot(c.provider,'provider-snapshot',provider_text,c.provider,provider_text,'provider')
        if language=='surface':
            options=['--core-library',c.provider,'--lake',c.tools['lake'],'--core-query','compiled']
            done=run('Source-check',[c.tools['python'],'-B',c.root/'surface/vive','check',candidate,*options])
            if done.returncode:
                need(done.returncode==2 and not done.stdout,'Source tool failure instead of structured refusal')
                value=c.rt.decode(done.stderr.decode());need(value.get('status')=='rejected' and 'diagnostic' in value,'unclassified Source failure')
                raise Rejected('Source-check',value)
            value=c.rt.decode(success(done,'Source-check'))
            same([value[k] for k in ('status','profile','core_admission')],['checked','scalar-0','not-run'],'Source check overclaimed')
            for selected in (False,True):
                argv=[c.tools['python'],'-B',c.root/'surface/vive','api',candidate,*options,*(['--entry','run'] if selected else [])]
                actual=c.rt.decode(success(run('api-'+str(selected),argv),'api'))
                try:same(actual,c.focus.api_literal(c.packet,selected),'public API changed')
                except ValueError as error:raise Rejected('API',dict(category='public-contract-changed')) from error
            directory=r.out/'emission';directory.mkdir()
            done=run('emit',[c.tools['python'],'-B',c.root/'surface/vive','emit-core-export',candidate,
                '--entry','run','--calls','inline','--export-name',entry,'--output',core,'--map',directory/'map.json',*options])
            same(success(done,'emit'),'','unexpected emitter stdout');r.retain(core,role='fresh-candidate-Core')
            r.retain(directory/'map.json',role='fresh-candidate-map')
        checked(core,'client-check',True);client_text=core.read_bytes().decode('utf-8')
        snapshot(core,'client-snapshot',client_text,c.provider,provider_text,'inline' if language=='surface' else 'Core')
        for i,row in enumerate(rows):
            script=r.out/'Reference'/str(i)/'provider.vive'
            text=c.adapter.transform_provider(provider_text,row['provider'])
            c.positive.raw_leaf_projection(provider_text,text,c.adapter._legacy)
            keep(script,text,'raw-leaf-only-provider');checked(script,'script-'+str(i)+'-check')
            projected=r.out/'Reference'/str(i)/'client.vive'
            text,changes=c.rt.project_imports(client_text,str(core),str(projected),str(c.provider),str(script))
            need(len(changes)==1,'projection changed more than the one provider import')
            keep(projected,text,'reversible-import-only-client');checked(projected,'projection-'+str(i)+'-check')
            done=run('Reference-'+str(i),[c.tools['lake'],'env',c.tools['lean'],'--run',c.reference,projected,entry,
                                       ','.join(map(str,row['inputs']))])
            actual=[c.rt.decode(line) for line in success(done,'Reference').splitlines()]
            try:same(actual,[expected[i]],'ordinary result/trap/Fault differs')
            except ValueError as error:raise Rejected('Reference',dict(history=row['id'],actual=actual,expected=[expected[i]])) from error
            r.data['observations'].append(dict(backend='Reference',history=row['id'],actual=actual));r.save()
        generated=success(run('export',[c.core/'nativeC','export',core,entry,'vive_r2_entry',
            '--trust-foreign-module',c.provider]),'export');c.codec.check_c_abi(generated,1)
        generated_path=keep(r.out/'generated.c',generated,'actual-Result2-C-export')
        argv=[c.tools['cc'],'-std=c11','-O2','-Werror=implicit-function-declaration','-Werror=incompatible-pointer-types',
              '-DVIVE_OBSERVER_REPORT','-DVIVE_R2_INPUT_WORDS=1','-I',c.root/'core/runtime',
              generated_path,c.transport,c.observer,'-o',binary]
        same(success(run('O2-build',argv,'build'),'build'),'','compiler stdout')
        for i,row in enumerate(rows):
            actual=c.rt.decode(success(run('O2-'+str(i),[binary,*c.codec.native_arguments(row)],'native',30),'native'))
            try:
                view=c.codec.check_native(actual,row,'result')
                same({k:actual[k] for k in row['custody']},row['custody'],'explicit custody counters differ')
            except ValueError as error:raise Rejected('native',dict(history=row['id'],reason=str(error),actual=actual)) from error
            r.data['observations'].append(dict(backend='native',history=row['id'],actual=actual,result=view));r.save()
        snapshot(c.provider,'provider-final',provider_text,c.provider,provider_text,'provider')
        same(len(r.data['observations']),6,'missing three Reference/three O2 observations')
        r.data['status']='accepted-finite-E05-candidate'
    except Rejected as error:
        r.data.update(status='rejected-E05-candidate',candidate_refusal=dict(stage=error.stage,detail=error.detail))
    except BaseException as error:
        r.fail(error,stage);r.data['status']='failed-E05-grader';raise
    finally:
        try:
            for output in r.owned:
                if output not in r.retired:r.retire(output,'candidate-final')
            need(not any(p.exists() or p.is_symlink() for p in r.owned),'owned native output remains')
            guard('final')
        except BaseException as error:r.fail(error,'retirement-or-final-guard');r.data['status']='failed-E05-grader';raise
        finally:r.save()
    return deepcopy(r.data)
