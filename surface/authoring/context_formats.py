#!/usr/bin/env python3
"""Measure frozen context formats without changing the plain-source control."""
import argparse
import json
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile

ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT))
from surface.tools import context, edit
from surface.tools.core_interface import query
from surface.tools.core_interface import ProviderSource

CORPUS=ROOT/'surface/tests/context/formats.json'


def git(*args):
    return subprocess.check_output(['git',*args],cwd=ROOT,text=True).strip()


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake',required=True)
    parser.add_argument('--report',type=Path,required=True)
    args=parser.parse_args()
    import tiktoken
    assert tiktoken.__version__=='0.12.0'
    tasks=json.loads(CORPUS.read_text())['tasks'];snapshots={};inputs={CORPUS,Path(__file__).resolve()}
    inputs.update((ROOT/'core/Vive/Surface').rglob('*.lean'))
    inputs.update([ROOT/'surface/tools/context.py',ROOT/'surface/tools/edit.py',ROOT/'core/tools/declarations.lean'])
    inputs.update((ROOT/'core/Vive').rglob('*.lean'))
    for task in tasks:
        path=ROOT/task['path'];data,_=edit.read_source(path);graph,entry=edit.source_graph(path,data)
        snapshots[task['id']]=(graph.sources(),edit.source_revision(graph,entry))
        inputs.update(path.parent/name for name in graph.sources())
        if task.get('library'):inputs.add(ROOT/task['library'])
        inputs.update(ROOT/p for p in task.get('library_dependencies',[]))
    relative=sorted(p.relative_to(ROOT).as_posix() for p in inputs)
    subprocess.check_output(['git','ls-files','--error-unmatch','--',*relative],cwd=ROOT)
    assert subprocess.run(['git','diff','--quiet','HEAD','--',*relative],cwd=ROOT).returncode==0,'commit counting inputs first'
    base=git('rev-parse','HEAD')
    encodings={name:tiktoken.get_encoding(name) for name in ('cl100k_base','o200k_base')}
    report=dict(status='running',passed=False,freeze_commit='8c2dbb66',counting_provenance=dict(commit=base,inputs=relative,tracked_inputs_clean=True),
        tokenizer='tiktoken '+tiktoken.__version__,core_query='Actual checked declaration query; Lake rebuilds its dependency at the counting source revision.',tasks=[])
    def save():
        args.report.parent.mkdir(parents=True,exist_ok=True);args.report.write_text(json.dumps(report,indent=2)+'\n')
    save();libraries={}
    try:
        for task in tasks:
            path=ROOT/task['path'];files,revision=snapshots[task['id']];library=None;common=''
            if task.get('library'):
                library_path=ROOT/task['library'];common=library_path.read_text()
                for dependency in task.get('library_dependencies',[]):common+='\n'+(ROOT/dependency).read_text()
                if task['library'] not in libraries:
                    libraries[task['library']]=ProviderSource(library_path,query(library_path,lake=args.lake))
                library=libraries[task['library']]
            full_reply=dict(revision=revision,**({'source':files[path.name]} if len(files)==1 else {'files':files}))
            exchanges={'full':[dict(command='read',source=task['path']),full_reply]}
            replies={}
            for form in ('structured','source','auto'):
                request=dict(command='context',source=task['path'],entry=task['entry'],dependencies=True)
                if form!='structured':request['format']=form
                if task.get('library'):request['core_library']=task['library']
                reply=context.inspect(path,task['entry'],library=library,dependencies=True,output_format=form)
                assert reply['revision']==revision and reply['validation']=='surface-check-passed'
                replies[form]=reply;exchanges[form]=[request,reply]
            assert replies['source']['files']==files
            byte_sizes={name:len(context.serialized(reply).encode('utf-8')) for name,reply in replies.items()}
            expected='source' if byte_sizes['source']<byte_sizes['structured'] else 'structured'
            assert replies['auto']==replies[expected]
            with tempfile.TemporaryDirectory() as directory:
                restored=Path(directory)
                for name,text in replies['source']['files'].items():
                    target=restored/name;target.parent.mkdir(parents=True,exist_ok=True);target.write_text(text)
                replay=context.inspect(restored/path.name,task['entry'],library=library,dependencies=True)
                assert replay==replies['structured'],'reconstructed context differs'
            counts={}
            for name,encoding in encodings.items():
                tokens=lambda s:len(encoding.encode(s,disallowed_special=()))
                totals={kind:sum(tokens(context.serialized(part)) for part in exchange) for kind,exchange in exchanges.items()}
                shared=tokens(common)
                counts[name]=dict(tokens=totals,ratios_to_full={kind:totals[kind]/totals['full'] for kind in replies},
                    auto_to_structured=totals['auto']/totals['structured'],shared_provider_source=shared,
                    cold_auto_to_full=(totals['auto']+shared)/(totals['full']+shared))
            report['tasks'].append(dict(**task,auto_format=expected,reply_bytes=byte_sizes,source_reconstruction='exact-checked-context',exchanges=exchanges,counts=counts))
            save()
        assert base==git('rev-parse','HEAD'),'HEAD changed while counting'
        assert subprocess.run(['git','diff','--quiet','HEAD','--',*relative],cwd=ROOT).returncode==0,'counting inputs changed'
        report.update(status='passed',passed=True,whole_agent_cost='unmeasured',minimum_gate_established=False,
            medians={name:{kind:statistics.median(row['counts'][name]['ratios_to_full'][kind] for row in report['tasks']) for kind in ('structured','source','auto')} for name in encodings},
            limits=['Seventeen visible, preselected development tasks; no agent accuracy or held-out task study.',
                'All compact request/reply bytes count, including format flags and repeated metadata.',
                'Auto minimizes reply UTF-8 bytes, not model tokens or complete task cost.',
                'Plain source remains the stronger control; it receives no invented metadata overhead.',
                'Shared Core provider and listed fixture source are counted equally in cold totals; builtin storage and foreign C implementations remain excluded.',
                'Reconstruction validates the same snapshot and resolved context; no new native execution or Core admission claim.',
                'External provider/compiler bytes are not bound by the returned source revision.',
                'Provider framing, tool schemas, teaching, intent, tests, reasoning, repairs and model cache behavior are unmeasured.'])
    except Exception as error:
        report.update(status='failed',passed=False,error=str(error));raise
    finally:save()
    print(json.dumps(dict(status=report['status'],tasks=len(report['tasks']),medians=report['medians'])))


if __name__=='__main__':main()
