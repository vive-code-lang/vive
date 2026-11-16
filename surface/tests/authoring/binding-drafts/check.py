"""Finite development replay; expectations come only from the manual packet."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[4]
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from surface.authoring.binding_drafts import draft_binding, recheck


def require(value, message):
    if not value:
        raise ValueError(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--revision', required=True)
    parser.add_argument('--lake', type=Path, required=True)
    args = parser.parse_args()
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    report = dict(status='running', commands=[], reference=[], native=[], retired=[])
    owned, exit_code = [], 1

    def save():
        (out/'report.json').write_text(json.dumps(report, indent=2)+'\n')

    def git(*argv):
        return subprocess.check_output(['git', *argv], cwd=ROOT, text=True).strip()

    try:
        revision = git('rev-parse', 'HEAD')
        require(revision == git('rev-parse', args.revision), 'HEAD differs from requested revision')
        require(args.lake.is_absolute() and args.lake.is_file(), 'absolute Lake required')
        require(not git('status', '--porcelain', '--untracked-files=no', '--',
                        'core', 'surface/authoring/binding_drafts.py', str(HERE.relative_to(ROOT))),
                'packet/compiler sources must be clean')
        tools = {n: ROOT/'core/.lake/build/bin'/n for n in ('declarations', 'vive', 'nativeC')}
        tools['surfaceCompiler'] = ROOT/'core/.lake/build/bin/surfaceCompiler'
        tools['cc'] = Path(shutil.which('cc'))
        tool_stats = {n: tuple(p.stat()[k] for k in (6, 8, 9)) for n,p in tools.items()}
        env = dict(os.environ, PATH=str(args.lake.parent)+os.pathsep+os.environ.get('PATH',''))

        def guard():
            require(git('rev-parse', 'HEAD') == revision, 'HEAD changed during replay')
            require(all(tuple(p.stat()[k] for k in (6, 8, 9)) == tool_stats[n]
                        for n,p in tools.items()), 'tool changed during replay')

        def run(label, argv):
            guard()
            result = subprocess.run(list(map(str, argv)), cwd=ROOT/'core', env=env,
                                    capture_output=True, text=True, timeout=180)
            report['commands'].append(dict(label=label, argv=list(map(str,argv)),
                exit=result.returncode, stdout=result.stdout, stderr=result.stderr))
            save()
            require(result.returncode == 0, label+': unexpected exit '+str(result.returncode))
            guard()
            return result.stdout

        report.update(revision=revision, scope='Finite development replay, prebuilt Core tools; not clean-room build association, full qualification, provider edit/freshness mutation or whole-agent cost evidence.')
        packet = json.loads((HERE/'CASES.json').read_text())
        provider = HERE/'provider.vive'
        snapshot = json.loads(run('declarations-before', [tools['declarations'], '--snapshot', provider]))
        options = {'experimentalWordOutcomes': True}
        draft = draft_binding(snapshot['interface'], target='probe',
            parameters=[('n','Byte'),('mode','Mode')], success='Byte', error='Code', provider_options=options)
        require(draft.prototype == packet['prototype'], 'draft differs from independent prototype')
        require(draft.plan['inputs'] == packet['input_indices'], 'physical input mapping differs')
        template = (HERE/'template.vive').read_text()
        recheck(draft, template, interface=snapshot['interface'], provider_options=options)
        report.update(prototype=draft.prototype, input_indices=draft.plan['inputs'], contexts=len(packet['rows']))
        for treatment in ('explicit', 'draft'):
            text = (template.replace('/* BINDING_DRAFT */',packet['prototype'])
                    if treatment == 'explicit' else draft.source(template))
            work = out/treatment
            work.mkdir()
            source = work/'source.vive'
            source.write_text(text)
            for mode in ('inline', 'shared'):
                target, c = work/(mode+'.vive'), work/(mode+'.c')
                run(treatment+'-'+mode+'-emit', [ROOT/'surface/vive', 'emit-core-export', source,
                    '--entry','run','--calls',mode,'--core-library',provider,'--core-query','compiled',
                    '--lake',args.lake,'--output',target])
                run(treatment+'-'+mode+'-Core', [tools['vive'],'check',target])
                tape = work/(mode+'-inputs.json')
                tape.write_text(json.dumps([dict(id=r['id'],procedure='surface_export',
                    inputs=[dict(kind='word',value=v) for v in r['inputs']]) for r in packet['rows']])+'\n')
                observations = json.loads(run(treatment+'-'+mode+'-Reference', [args.lake,'env','lean','--run',
                    ROOT/'surface/tests/host-ordering/HostReference.lean',target,tape]))
                require(len(observations) == len(packet['rows']), 'Reference cohort differs')
                for row,actual in zip(packet['rows'],observations):
                    require((actual['id'],actual['ok'],actual['words']) == (row['id'],row['ok'],row['words']), 'Reference differs: '+row['id'])
                    report['reference'].append(dict(treatment=treatment,mode=mode,observed=actual))
                c.write_text(run(treatment+'-'+mode+'-nativeC', [tools['nativeC'],'export',target,'surface_export','vive_draft_run']))
                for opt in ('0','2'):
                    binary = work/(mode+'-O'+opt)
                    owned.append(binary)
                    run(treatment+'-'+mode+'-cc'+opt, [tools['cc'],'-std=c11','-O'+opt,
                        '-I',ROOT/'core/runtime',c,HERE/'observer.c','-o',binary])
                    for row in packet['rows']:
                        actual = json.loads(run(treatment+'-'+mode+'-O'+opt+'-'+row['id'],[binary,*row['inputs']]))
                        require((actual['ok'],actual['words']) == (row['ok'],row['words']), 'native differs: '+row['id'])
                        require(actual['raw'] == (row['words'][0] if row['ok'] else 987654321), 'output sentinel changed')
                        report['native'].append(dict(treatment=treatment,mode=mode,opt=opt,id=row['id'],observed=actual))
        require(snapshot == json.loads(run('declarations-after',[tools['declarations'],'--snapshot',provider])), 'provider snapshot changed')
        require(len(report['reference']) == 28 and len(report['native']) == 56, 'incomplete replay')
        report.update(status='passed', counts=dict(reference=28,native=56))
        exit_code = 0
    except Exception as error:
        report.update(status='failed',failure=str(error))
    finally:
        for binary in owned:
            if binary.is_file():
                stat = binary.stat()
                report['retired'].append(dict(path=str(binary),bytes=stat.st_size,allocated=stat.st_blocks*512))
                binary.unlink()
        save()
        (out/'actual.exit').write_text(str(exit_code)+'\n')
    print(json.dumps({k:report.get(k) for k in ('status','failure','counts')}))
    return exit_code


if __name__ == '__main__':
    raise SystemExit(main())
