#!/usr/bin/env python3
"""Unimplemented flat-match notation screen; not a compiler or authoring gate."""
import argparse
import json
from pathlib import Path
import subprocess
import tiktoken

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[3]


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args()
    assert tiktoken.__version__=='0.12.0'
    source=(HERE/'inferred.vive').read_text()
    start,end=source.index('combine('),source.index('pub run(')
    flat=(HERE/'flat-match.txt').read_text()
    candidate=source[:start]+flat+source[end:]
    counts={}
    for name in ('cl100k_base','o200k_base'):
        enc=tiktoken.get_encoding(name)
        count=lambda text:len(enc.encode(text,disallowed_special=()))
        counts[name]=dict(implemented_source=count(source),candidate_source=count(candidate),
            implemented_combiner=count(source[start:end]),candidate_combiner=count(flat),
            source_saving=count(source)-count(candidate))
    report=dict(status='unimplemented-source-screen',tiktoken=tiktoken.__version__,counts=counts,
        git_base=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip(),
        sources=['surface/authoring/resources/nested/inferred.vive',
                 'surface/authoring/resources/nested/flat-match.txt'],
        grammar_admitted=False,executed=False,minimum_gate_established=False,
        conclusion='Six source tokens saved in this visible task; insufficient evidence to prioritize new match syntax.',
        limitations=['No behavior, exhaustiveness, evaluation-order or compiler-cost qualification of the candidate.',
            'The original contract/provider and entry remain unchanged text; only the combiner is replaced.',
            'A source screen does not measure whole-agent cost or establish a general rejection of multi-scrutinee matching.'])
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(counts,indent=2))


if __name__=='__main__':main()
