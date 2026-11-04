"""Qualify normal contextual-position tools, imports, edits and zero-word exports."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
sys.path.insert(0, str(ROOT))
from surface.tests.cross_layer.processes import run_process
CORE = ROOT / 'core/.lake/build/bin'
MODES = {'O0': ['-O0'], 'O2': ['-O2'], 'sanitized': [
    '-O1', '-g', '-fsanitize=address,undefined', '-fno-sanitize-recover=all', '-fno-omit-frame-pointer']}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lake', type=Path, required=True)
    p.add_argument('--core-tools-built-from', required=True)
    p.add_argument('--freeze', required=True)
    p.add_argument('--artifacts', type=Path, required=True)
    args = p.parse_args(); out, lake = args.artifacts.resolve(), args.lake.resolve()
    out.mkdir(parents=True, exist_ok=False)
    def git(*a): return subprocess.check_output(['git', *a], cwd=ROOT, text=True).strip()
    revision, built, frozen = git('rev-parse', 'HEAD'), git('rev-parse', args.core_tools_built_from), git('rev-parse', args.freeze)
    def unchanged():
        assert git('rev-parse', 'HEAD') == revision
        assert not git('status', '--porcelain', '--', 'core', 'surface/compiler', 'surface/tools', str(HERE.relative_to(ROOT)))
    unchanged(); assert not git('diff', built, revision, '--', 'core')
    assert subprocess.check_output(['git', 'show', frozen + ':' + str((HERE / 'position-tools.json').relative_to(ROOT))], cwd=ROOT) == (HERE / 'position-tools.json').read_bytes()
    contract = json.loads((HERE / 'position-tools.json').read_text())
    report = dict(status='running', route='normal-position-tools-v1', source_revision=revision,
        core_tools_built_from=built, contract_freeze=frozen, commands=[], artifacts=[], cases=[],
        reference_observations=0, native_observations=0, core_admissions=0,
        stale_refusals=0, invalid_edit_refusals=0,
        limits='Later held-out tool/zero-word ABI cases;test bridge calls generated declaration directly. '
               'No Source scalar inputs,production adapter,new ABI or performance claim.')
    def norm(v): return str(v).replace(str(out), '$RUNS').replace(str(lake), '$LAKE').replace(str(ROOT), '$VIVE_ROOT')
    def save():
        temp=out/'report.tmp'; temp.write_text(norm(json.dumps(report,indent=2))+'\n');temp.replace(out/'report.json')
    def run(label, argv, code=0, cwd=ROOT):
        try: r=run_process(argv,cwd=cwd,timeout=180,env={**os.environ,'ASAN_OPTIONS':'detect_leaks=1','UBSAN_OPTIONS':'halt_on_error=1'})
        except subprocess.TimeoutExpired as e:
            report['commands'].append(dict(label=label,argv=list(map(norm,argv)),outcome='timeout',stdout=norm(e.stdout or ''),stderr=norm(e.stderr or '')));save();raise
        report['commands'].append(dict(label=label,argv=list(map(norm,argv)),cwd=norm(cwd),exit_code=r.returncode,stdout=norm(r.stdout),stderr=norm(r.stderr)));save()
        assert r.returncode==code,(label,r.stdout,r.stderr)
        assert not r.stderr if code==0 else not r.stdout
        return r.stdout if code==0 else r.stderr
    def cli(label, action, source, provider, extra=(), code=0, json_reply=True):
        text=run(label,[ROOT/'surface/vive',*action,source,*extra,'--core-library',provider,'--core-query','compiled','--lake',lake],code)
        return json.loads(text) if json_reply else text
    def context(label, source, provider):
        return json.loads(run(label,[sys.executable,ROOT/'surface/tools/context.py',source,'--entry','run','--format','structured','--core-library',provider,'--core-query','compiled','--lake',lake]))
    def execute(label, directory, source, provider, strategy, rows):
        directory.mkdir(); program,mapping=directory/'program.vive',directory/'program.map.json'
        assert cli(label+'-emit',['emit-core-export'],source,provider,
            ['--entry','run','--calls',strategy,'--output',program,'--map',mapping],json_reply=False)==''
        run(label+'-admit',[CORE/'vive','check',program]);report['core_admissions']+=1
        tape=[dict(id=r['id'],bytes=list(bytes.fromhex(r['hex'])),inputs=[],ok=r['ok'],words=r['words'],fault=None) for r in rows]
        cases=directory/'cases.json';cases.write_text(json.dumps(tape)+'\n')
        ref=json.loads(run(label+'-reference',[lake,'env','lean','--run',HERE/'PositionReference.lean',program,'surface_export',cases],cwd=ROOT/'core'))
        assert ref==dict(cases=len(rows),fault_sites=[],observations=[dict(id=r['id'],ok=r['ok'],words=r['words'],fault=None,unchanged_memory=True,allocations=0) for r in rows])
        report['reference_observations']+=len(rows)
        generated=directory/'generated.c';generated.write_text(run(label+'-export',[CORE/'nativeC','export',program,'surface_export','vive_zero']))
        bridge=directory/'bridge.c'
        bridge.write_text('''/* Test-only call through the actual generated zero-word declaration. */
#include "generated.c"
bool vive_position(const uint8_t *input,size_t count,uint64_t a,uint64_t b,
                   uint64_t c,uint64_t *first,uint64_t *second) {
  return vive_zero(input,count,first,second);
}
''')
        observed=[]
        for mode,flags in MODES.items():
            binary=directory/mode
            run(label+'-'+mode+'-build',['clang-18','-std=c11',*flags,'-DOUTPUT_WORDS=2','-I',ROOT/'core/runtime',bridge,HERE/'position_observer.c','-o',binary])
            for placement in ('left','right'):
                for row in rows:
                    actual=json.loads(run(label+'-'+mode+'-'+placement+'-'+row['id'],[binary,row['hex'],0,0,0,placement]))
                    assert actual==dict(ok=row['ok'],words=row['words'],trace=[]),(label,row,actual)
                    observed.append(dict(mode=mode,placement=placement,case=row['id'],observed=actual));report['native_observations']+=1
        report['artifacts'].append(dict(subject=label,source=source.read_text(),core=program.read_text(),mapping=json.loads(mapping.read_text()),reference_input=tape,reference=ref,bridge=bridge.read_text(),native=observed));save()
    save()
    try:
        run('clang-version',['clang-18','--version'])
        run('lean-version',[lake,'env','lean','--version'],cwd=ROOT/'core')
        for case in contract['cases']:
            unchanged();directory=out/case['id'];directory.mkdir()
            for name,text in case['files'].items():
                path=directory/name;path.parent.mkdir(parents=True,exist_ok=True);path.write_text(text);path.chmod(contract['file_mode'])
            source=directory/'source.vive';subject=directory/case['edit_file'];fragment=directory/'body.txt'
            provider=directory/'provider.vive';provider.write_bytes((HERE.parent/'window-outcomes/provider.vive').read_bytes())
            entry=case['edit_entry'];before=None
            for state in ('original','edited'):
                prefix=case['id']+'-'+state
                if state=='edited':
                    inspection=cli(prefix+'-target-inspect',['edit','inspect'],subject,provider,['--entry',entry])
                    fragment.write_text(contract['after_body'])
                    applied=cli(prefix+'-apply',['edit','apply'],subject,provider,['--entry',entry,'--expect',inspection['revision'],'--body-file',fragment])
                    assert applied['revision']!=inspection['revision']
                    current=subject.read_bytes()
                    stale=cli(prefix+'-stale-helper',['edit','apply'],subject,provider,['--entry',entry,'--expect',inspection['revision'],'--body-file',fragment],2)
                    assert stale['code']=='E_STALE';report['stale_refusals']+=1
                    root_stale=cli(prefix+'-stale-root',['edit','apply'],source,provider,['--entry','run','--expect',before['inspection']['revision'],'--body-file',fragment],2)
                    assert root_stale['code']=='E_STALE';report['stale_refusals']+=1
                    fragment.write_text(contract['invalid_body'])
                    invalid=cli(prefix+'-invalid',['edit','apply'],subject,provider,['--entry',entry,'--expect',applied['revision'],'--body-file',fragment],2)
                    assert invalid['diagnostic']['code']==contract['invalid_code'];report['invalid_edit_refusals']+=1
                    assert subject.read_bytes()==current
                checked=cli(prefix+'-check',['check'],source,provider);assert checked['status']=='checked'
                api=cli(prefix+'-api',['api'],source,provider,['--entry','run'])
                ctx=context(prefix+'-context',source,provider)
                inspected=cli(prefix+'-inspect',['edit','inspect'],source,provider,['--entry','run'])
                assert api['profile']==ctx['profile']=='scalar-0-readonly-bytes'
                assert ctx['functions']['run']['parameters']==[['input','Bytes','view']]
                assert ctx['boundaries']['core_admission']=='not-run'
                record=dict(case=case['id'],state=state,api=api,context=ctx,inspection=inspected,
                            files={name:(directory/name).read_text() for name in case['files']})
                if before is not None:
                    assert api['fingerprint']==before['api']['fingerprint']
                    assert ctx['revision']!=before['context']['revision']
                else:before=record
                report['cases'].append(record)
                for strategy in ('inline','shared'):
                    execute(prefix+'-'+strategy,directory/(state+'-'+strategy),source,provider,strategy,contract[state])
            duplicate=directory/'retarget.vive';duplicate.write_bytes(provider.read_bytes())
            retarget=cli(case['id']+'-retarget-inspect',['edit','inspect'],source,duplicate,['--entry','run'])
            current=cli(case['id']+'-current-inspect',['edit','inspect'],source,provider,['--entry','run'])
            assert retarget['revision']!=current['revision']
            stale=cli(case['id']+'-retarget-stale',['edit','apply'],source,duplicate,['--entry','run','--expect',current['revision'],'--body-file',fragment],2)
            assert stale['code']=='E_STALE';report['stale_refusals']+=1
            for name in case['files']:
                path=directory/name;assert path.stat().st_mode&0o777==contract['file_mode'];assert not list(path.parent.glob('.*.tmp'))
        unchanged();report['status']='passed'
    except BaseException:report['status']='failed';raise
    finally:save()
    print(json.dumps({k:report[k] for k in ('status','core_admissions','reference_observations','native_observations','stale_refusals','invalid_edit_refusals')}))


if __name__=='__main__':main()
