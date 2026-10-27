#!/usr/bin/env python3
"""Locate source overhead in the qualified nested fixture; not an efficiency gate."""
import argparse
import json
from pathlib import Path
import subprocess
import tiktoken

ROOT = Path(__file__).resolve().parents[3]
SOURCE = Path('surface/tests/resources/nested/program.vive')
PROVIDER = Path('surface/tests/resources/nested/library.vive')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    assert tiktoken.__version__ == '0.12.0'
    text = (ROOT / SOURCE).read_text()
    parts = {'contracts':text[:text.index('combine(')],
             'cause_combiner':text[text.index('combine('):text.index('inspect(')],
             'edit_helper':text[text.index('inspect('):text.index('pub run(')],
             'entry':text[text.index('pub run('):]}
    assert ''.join(parts.values()) == text
    counts = {}
    for name in ('cl100k_base', 'o200k_base'):
        tokenizer = tiktoken.get_encoding(name)
        count = lambda source:len(tokenizer.encode(source,disallowed_special=()))
        counts[name] = dict(partitions={k:count(v) for k,v in parts.items()},
                            complete_client=count(text), shared_provider=count((ROOT/PROVIDER).read_text()))
    report = dict(status='source-partition-screen', source=str(SOURCE), provider=str(PROVIDER),
        git_base=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip(),
        tiktoken=tiktoken.__version__, counts=counts, minimum_gate_established=False,
        whole_agent_cost='unmeasured', core_baseline='not yet authored or qualified',
        limitations=['One visible development fixture, not a held-out authoring task.',
            'Partition counts tokenize each segment separately; the complete client is counted independently.',
            'The shared provider is counted separately; harnesses, tool context and repair cost are not counted.',
            'No comparison with generated Core, invented free prelude, runtime claim or 2x result.'])
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(counts,indent=2))


if __name__=='__main__':main()
