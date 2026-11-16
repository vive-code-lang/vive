#!/usr/bin/env python3
"""Count complete qualified source and explicit dependency-context exchanges."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import tiktoken
from evidence import ARMS, SELECTED_ARMS, validate

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0,str(ROOT))
from surface.tools.native_frontend import request as frontend_request
from surface.tools import context, edit


def serialized(value):
    return json.dumps(value,separators=(',',':'),ensure_ascii=False)


def git(*args):
    return subprocess.check_output(['git',*args],cwd=ROOT,text=True).strip()


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--evidence',type=Path,default=ROOT/'docs/spec/results/surface-outcome-reuse.json')
    parser.add_argument('--selected-evidence',type=Path,help='include separately qualified conditional-select Core controls')
    args=parser.parse_args()
    assert tiktoken.__version__=='0.12.0'
    evidence_path=args.evidence.resolve()
    evidence=json.loads(evidence_path.read_text());validate(evidence)
    arms=ARMS
    qualifications={arm:dict(evidence=evidence_path.relative_to(ROOT).as_posix(),
        execution_source=evidence['execution_source'],core_tools_built_from=evidence['core_tools_built_from']) for arm in arms}
    extra_inputs=[]
    if args.selected_evidence:
        selected_path=args.selected_evidence.resolve()
        additional=json.loads(selected_path.read_text());validate(additional,selected=True)
        arms=(*arms,*SELECTED_ARMS);extra_inputs.append(selected_path)
        qualifications.update({arm:dict(evidence=selected_path.relative_to(ROOT).as_posix(),
            execution_source=additional['execution_source'],core_tools_built_from=additional['core_tools_built_from']) for arm in SELECTED_ARMS})
    sources=[p for arm in arms for p in sorted((HERE/arm).glob('*.vive'))]
    for path in sources:
        relative=path.relative_to(ROOT).as_posix()
        source_pin=qualifications[path.parent.name]['execution_source']
        assert subprocess.check_output(['git','show',source_pin+':'+relative],cwd=ROOT)==path.read_bytes(),relative
    inputs=sorted({p.relative_to(ROOT).as_posix() for p in [*sources,*extra_inputs,evidence_path,HERE/'count.py',HERE/'evidence.py',
        HERE/'PROTOCOL.md',HERE/'cases.json',*(ROOT/'core/Vive/Surface').rglob('*.lean'),
        ROOT/'surface/tools/edit.py',ROOT/'surface/tools/context.py']})
    subprocess.check_output(['git','ls-files','--error-unmatch','--',*inputs],cwd=ROOT)
    assert subprocess.run(['git','diff','--quiet','HEAD','--',*inputs],cwd=ROOT).returncode==0,'commit counting code and inputs first'
    provenance=dict(commit=git('rev-parse','HEAD'),inputs=inputs,tracked_inputs_clean=True)
    encodings={name:tiktoken.get_encoding(name) for name in ('cl100k_base','o200k_base')}
    def tokens(encoding,value):return len(encoding.encode(value,disallowed_special=()))
    source_counts={};exchanges=[];context_counts={}
    for name,encoding in encodings.items():
        rows=[]
        for count in (1,2,8):
            counts={}
            for arm in arms:
                clients=[HERE/arm/f'client{k}.vive' for k in range(1,count+1)]
                shared=([HERE/arm/('policy.vive' if arm.startswith('surface') else 'library.vive')]
                        if arm.endswith('modular') else [])
                own=[tokens(encoding,p.read_text()) for p in clients]
                setup=sum(tokens(encoding,p.read_text()) for p in shared)
                counts[arm]=dict(unique_project_tokens=sum(own)+setup,
                    per_client_cold_tokens=[n+setup for n in own],
                    uncached_cold_total=sum(own)+count*setup,
                    files=[p.relative_to(HERE).as_posix() for p in [*shared,*clients]])
            best=min(counts[a]['unique_project_tokens'] for a in arms if a.startswith('core-'))
            rows.append(dict(clients=count,arms=counts,strongest_core_tokens=best,
                surface_best_core_ratios={a:counts[a]['unique_project_tokens']/best for a in ('surface-flat','surface-modular')}))
        source_counts[name]=rows
    for client in range(1,9):
        path=HERE/'surface-modular'/f'client{client}.vive'
        request_source=path.relative_to(HERE).as_posix()
        snapshot=edit.inspect(path,'run')
        selected=context.inspect(path,'run');expanded=context.inspect(path,'run',['policy.combine'])
        reachable=context.inspect(path,'run',dependencies=True)
        source_reply=context.inspect(path,'run',dependencies=True,output_format='source')
        auto_reply=context.inspect(path,'run',dependencies=True,output_format='auto')
        captured_files = edit.source_graph(path,path.read_bytes())[0].sources()
        assert source_reply['files']==captured_files
        with tempfile.TemporaryDirectory() as directory:
            root=Path(directory)
            for name,text in source_reply['files'].items():
                target=root/name;target.parent.mkdir(parents=True,exist_ok=True);target.write_text(text)
            assert frontend_request('api',path=str(root/path.name),entry='run')==frontend_request('api',path=str(path),entry='run')
        assert auto_reply in (reachable,source_reply)
        assert len(serialized(auto_reply).encode())==min(len(serialized(x).encode()) for x in (reachable,source_reply))
        assert selected['revision']==expanded['revision']==reachable['revision']==snapshot['revision']
        assert set(reachable['functions'])=={'run','policy.combine'}
        assert reachable['functions']['policy.combine']['body'].startswith('{')
        assert 'omitted' in selected['functions']['policy.combine']['body']
        full=[dict(command='read-sources',source=request_source),
              dict(revision=snapshot['revision'],files=captured_files)]
        first=[dict(command='context',source=request_source,entry='run'),selected]
        follow=[dict(command='context',source=request_source,entry='run',expand=['policy.combine']),expanded]
        exchanges.append(dict(client=client,full_source=full,
            selected_api=[dict(command='api',source=request_source,entry='run'),frontend_request('api',path=str(path),entry='run')],
            selected_body=first,selected_then_expanded=first+follow,
            reachable_body=[dict(command='context',source=request_source,entry='run',dependencies=True),reachable],
            source_context=[dict(command='context',source=request_source,entry='run',dependencies=True,format='source'),source_reply],
            auto_context=[dict(command='context',source=request_source,entry='run',dependencies=True,format='auto'),auto_reply]))
    for name,encoding in encodings.items():
        rows=[]
        for count in (1,2,8):
            counts={key:sum(tokens(encoding,serialized(row[key])) for row in exchanges[:count])
                    for key in ('full_source','selected_api','selected_body','selected_then_expanded','reachable_body','source_context','auto_context')}
            rows.append(dict(clients=count,uncached_request_response_tokens=counts,
                behavior_context_full_source_ratios={k:counts[k]/counts['full_source'] for k in ('selected_then_expanded','reachable_body','source_context','auto_context')}))
        context_counts[name]=rows
    with tempfile.TemporaryDirectory() as directory:
        root=Path(directory);shutil.copytree(HERE/'surface-modular',root,dirs_exist_ok=True)
        entry=root/'client1.vive';dependency=root/'policy.vive';original=dependency.read_text()
        before=edit.inspect(entry,'run');api=frontend_request('api',path=str(entry),entry='run')
        dependency.write_text(original.replace('Both(primary,cleanup)','Both(cleanup,primary)'))
        private=edit.inspect(entry,'run');private_api=frontend_request('api',path=str(entry),entry='run')
        assert private['revision']!=before['revision'] and private_api==api
        dependency.write_text(original.replace('Code = 0..7','Code = 0..8'))
        public=edit.inspect(entry,'run');public_api=frontend_request('api',path=str(entry),entry='run')
        assert public['revision']!=before['revision'] and public_api!=api
        changes=dict(implementation_revision_changed=True,implementation_api_unchanged=True,
            public_revision_changed=True,public_api_changed=True,
            scope='Source/API freshness observations only; changed programs are not execution-qualified here.')
    assert provenance['commit']==git('rev-parse','HEAD')
    assert subprocess.run(['git','diff','--quiet','HEAD','--',*inputs],cwd=ROOT).returncode==0
    report=dict(status='counted-after-finite-behavior-checks',counting_provenance=provenance,
        arm_qualifications=qualifications,
        evidence=evidence_path.relative_to(ROOT).as_posix(),
        execution_source=evidence['execution_source'],core_tools_built_from=evidence['core_tools_built_from'],
        tokenizer='tiktoken '+tiktoken.__version__,source_counts=source_counts,context_counts=context_counts,
        exchanges=exchanges,dependency_changes=changes,minimum_gate_established=False,whole_agent_cost='unmeasured',
        limitations=['Visible diagnostic; no held-out agents or first-attempt success measurement.',
            'All unique authored dependency bodies count; repeated cold totals have no assumed cache.',
            'Context exchanges use explicit compact JSON envelopes; read-sources is a plain-source control, not a new CLI command.',
            'Selected API/body alone omit behavior; only complete/retrieved helper workflows receive comparison ratios.',
            'No Core typed-context service is invented. Retrieval ratios compare Surface workflows, not Surface/Core agent cost.',
            'Common dimension-only observer is surface/tests/propagation/transport.py; excluded equally from source authoring counts.',
            'Checked-source replies reconstruct identical APIs; automatic selection minimizes UTF-8 bytes, not model tokens.',
            'Teaching, model reasoning, repairs, failure-inclusive task cost, actual cache behavior and runtime performance remain unmeasured.'])
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(dict(source_counts=source_counts,context_counts=context_counts),indent=2))


if __name__=='__main__':main()
