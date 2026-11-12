#!/usr/bin/env python3
"""Exact pinned source-count diagnostic; no compiler/model/performance claims."""
import argparse
import importlib.metadata
import json
from pathlib import Path
import subprocess


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args()
    root=Path(__file__).resolve().parents[4]
    retained=json.loads((Path(__file__).parent/'results/source-counts.json').read_text())
    if importlib.metadata.version('tiktoken')!=retained['tokenizer']:
        raise ValueError('use the recorded tiktoken version; do not silently change tokenizer')
    import tiktoken
    out=args.output.resolve()
    if out.exists():raise ValueError('choose a fresh output directory')
    out.mkdir(parents=True)
    texts={}
    for key,pin in retained['pins'].items():
        value=subprocess.run(['git','show',pin['revision']+':'+pin['path']],cwd=root,capture_output=True,text=True,check=True).stdout
        texts[key]=value;(out/(key+'.vive')).write_text(value)
    core=texts['core_a'];end=core.index('\nend\n')+len('\nend\n')
    texts['core_primary_diagnostic']=core[:end]
    (out/'core_primary_diagnostic.vive').write_text(core[:end])
    actual={}
    for name in retained['encodings']:
        encoder=tiktoken.get_encoding(name)
        counts={k:len(encoder.encode(v)) for k,v in texts.items()}
        common=counts['provider']+counts['host']
        actual[name]={'counts':counts,'common':common,
            'candidate_plus_common':counts['candidate']+common,
            'old_source_plus_common':counts['old_source']+common,
            'core_full_plus_common_unequal_scope':counts['core_a']+common,
            'core_primary_plus_common_diagnostic':counts['core_primary_diagnostic']+common,
            'primary_diagnostic_core_over_candidate':[counts['core_primary_diagnostic'],counts['candidate']]}
    if actual!=retained['encodings']:raise ValueError('recorded exact source counts differ')
    (out/'summary.json').write_text(json.dumps({**retained,'encodings':actual},indent=2)+'\n')
    print(json.dumps(actual,indent=2))


if __name__=='__main__':main()
