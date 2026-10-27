#!/usr/bin/env python3
"""Diagnostic source counts for the frozen finite resource task, not an S3 gate."""
import argparse
import json
from pathlib import Path
import subprocess
import tiktoken

ROOT=Path(__file__).resolve().parents[3]
FILES={
    'surface_client':'surface/tests/resources/owned/program.vive',
    'surface_adapter':'surface/tests/resources/owned/library.vive',
    'core_client':'surface/tests/resources/exit-policy.vive',
    'shared_provider':'surface/tests/resources/exit-policy-foreign.vive',
}

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--surface-report',type=Path,required=True)
    parser.add_argument('--core-report',type=Path,required=True)
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--direct-report',type=Path)
    parser.add_argument('--policy-report',type=Path)
    args=parser.parse_args()
    assert tiktoken.__version__=='0.12.0'
    surface=json.loads(args.surface_report.read_text());core=json.loads(args.core_report.read_text())
    cases=json.loads((ROOT/'surface/tests/resources/exit-policy.json').read_text())['cases']
    expected=[c['expected'] for c in cases]
    assert surface['status']==core['status']=='passed'
    for records in surface['native'].values():assert [r['observed'] for r in records]==expected
    for records in core['native'].values():assert [r['observed'] for r in records]==expected
    assert len(surface['reference'])==26 and len(core['reference'])==13
    files=dict(FILES)
    direct=None
    if args.direct_report:
        direct=json.loads(args.direct_report.read_text())
        assert direct['status']=='passed' and direct['binding']=='direct'
        assert len(direct['reference'])==26
        for records in direct['native'].values():assert [r['observed'] for r in records]==expected
        files['direct_surface_client']='surface/tests/resources/owned/direct.vive'
    policy=None
    if args.policy_report:
        policy=json.loads(args.policy_report.read_text())
        assert policy['status']=='passed' and policy['source_variant']=='later-private-outcome-helpers'
        assert len(policy['reference'])==26
        for records in policy['native'].values():assert [r['observed'] for r in records]==expected
        files['policy_surface_client']='surface/tests/parameters/owned.vive'
    counts={}
    for name in ('cl100k_base','o200k_base'):
        tokenizer=tiktoken.get_encoding(name)
        tokens={key:len(tokenizer.encode((ROOT/path).read_text(),disallowed_special=())) for key,path in files.items()}
        total=tokens['surface_client']+tokens['surface_adapter']
        counts[name]={'tokens':tokens,'task_source_surface_core_ratio':total/tokens['core_client'],
            'including_shared_provider_ratio':(total+tokens['shared_provider'])/(tokens['core_client']+tokens['shared_provider']),
            'client_only_ratio_excludes_required_adapter':tokens['surface_client']/tokens['core_client']}
        if direct:
            counts[name].update(direct_surface_core_ratio=tokens['direct_surface_client']/tokens['core_client'],
                direct_including_shared_provider_ratio=(tokens['direct_surface_client']+tokens['shared_provider'])/(tokens['core_client']+tokens['shared_provider']),
                direct_vs_original_task_source_ratio=tokens['direct_surface_client']/total)
        if policy:
            counts[name].update(policy_surface_core_ratio=tokens['policy_surface_client']/tokens['core_client'],
                policy_including_shared_provider_ratio=(tokens['policy_surface_client']+tokens['shared_provider'])/(tokens['core_client']+tokens['shared_provider']))
            if direct:
                counts[name]['policy_vs_direct_source_ratio']=tokens['policy_surface_client']/tokens['direct_surface_client']
    report={'status':'counted-after-finite-behavior-checks','study':'owner-source-diagnostic-1',
        'git_base':subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip(),
        'source_paths':files,'tiktoken':tiktoken.__version__,'counts':counts,
        'surface_execution_base':surface['git_base'],'core_control_execution_base':core['git_base'],
        'case_ids':[c['id'] for c in cases],'whole_agent_cost':'unmeasured','held_out':False,
        'minimum_gate_established':False,'limitations':[
            'One development task, not a preregistered multi-family or whole-agent acceptance gate.',
            'Equivalent observations are qualified only for the frozen thirteen cases and bounded provider/input premise.',
            'The old Core control has no general out-of-domain provider/input guards; Surface does. Do not claim full public-contract equivalence.',
            'Counts include complete source and the required Surface forwarding adapter; generated Core is not the baseline.',
            'The shared provider is shown separately and included once per treatment in the full-source ratio.',
            'Teaching, query context, tool traffic, repair attempts, runtime and deployed bytes are not measured.']}
    if direct: report['direct_execution_base']=direct['git_base']
    if policy:
        report['policy_execution_base']=policy['git_base']
        report['limitations'].append('The complete policy source includes both helper bodies. Reuse across tasks and teaching cost are not measured; no helper is free or available only to one treatment.')
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(counts,indent=2))

if __name__=='__main__':main()
