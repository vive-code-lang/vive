#!/usr/bin/env python3
"""Post hoc path-sensitivity and invocation accounting; not a new agent trial."""
import argparse
import importlib
import importlib.metadata
import json
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[5]
sys.path.insert(0,str(ROOT))
REPORT=ROOT/'docs/research/results/borrowed-byte-calls/header-source-counts.json'


def counts():
    import tiktoken
    evidence=importlib.import_module('surface.tests.libraries.borrowed-bytes.av1.costs.evidence')
    data=evidence.expand(json.loads(REPORT.with_name('header-costs.json').read_text()));evidence.validate(data)
    surface=(HERE/'program.vive').read_text();core=(HERE/'control.vive').read_text()
    normalized='import header.vive\n'+core.split('\n',1)[1]
    commands={r['label']:r for r in data['commands']}
    result=dict(status='posthoc-accounting',runtime_source=data['source_revision'],tokenizer_version=importlib.metadata.version('tiktoken'),
        whole_agent_measured=False,path_normalization='Replace only the Core import path with header.vive; diagnostic source, not another compiled treatment.',
        invocation_scope='Warm iteration0 JSON argv templates only; no tool envelopes, teaching, emitted artifacts, replies, repairs or model turns. Not whole-task cost.',counts={})
    for name in ('cl100k_base','o200k_base'):
        encoder=tiktoken.get_encoding(name);count=lambda text:len(encoder.encode(text))
        s,c,n=count(surface),count(core),count(normalized);provider=data['tokens'][name]['common_provider']
        assert (s,c)==(data['tokens'][name]['surface'],data['tokens'][name]['core'])
        invocations={}
        for subject in ('core','ordinary-inline'):
            labels=next(r['commands'] for r in data['compiler_runs'] if r['subject']==subject and r['iteration']==0)
            invocations[subject]=sum(count(json.dumps(commands[label]['argv'],separators=(',',':'))) for label in labels)
        result['counts'][name]=dict(surface=s,core=c,path_normalized_core=n,common_provider=provider,
            canonical_client_ratio=s/c,path_normalized_client_ratio=s/n,
            canonical_with_provider_ratio=(s+provider)/(c+provider),
            path_normalized_with_provider_ratio=(s+provider)/(n+provider),invocation_templates=invocations)
    return result


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    group=parser.add_mutually_exclusive_group();group.add_argument('--write',action='store_true');group.add_argument('--check',action='store_true')
    args=parser.parse_args();data=counts()
    if args.write:REPORT.write_text(json.dumps(data,indent=2)+'\n')
    elif args.check:
        assert data==json.loads(REPORT.read_text());print('PASS: exact authored, path-normalized and invocation-template counts')
    else:print(json.dumps(data,indent=2))


if __name__=='__main__':main()
