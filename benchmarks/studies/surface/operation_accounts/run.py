#!/usr/bin/env python3
"""Recount complete lexical and staged clients with their actual generated adapters and interfaces."""
import argparse
from contextlib import nullcontext
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
TOOLS = HERE.parents[3]
sys.path.insert(0, str(TOOLS))
from benchmarks.studies.surface.history_source import historical_view
from benchmarks.tokenizer import python_command, select_environment

ROOT = Path(os.environ.get('VIVE_BENCH_CHECKOUT', TOOLS))
SOURCES = ('surface', 'docs/research/results', 'core/bench/resource')
RECORDS = {'wrapped': 'lexical-operation-source-counts', 'direct': 'direct-lexical-source-counts',
           'staged': 'staged-operation-source-counts'}


def recount(edition, out):
    name = RECORDS[edition]
    original = json.loads((ROOT / f'docs/research/results/{name}.json').read_text())
    with historical_view(ROOT, original['study_revision'], SOURCES) as study, \
         historical_view(ROOT, original['receiver_source_and_tools'], SOURCES) as source:
        subprocess.run([*python_command(), HERE/'inputs.py', edition, source, study, out], check=True)
        if edition == 'staged':
            script = 'staged_count.py'
            arguments = ['--core-run', out/'staged-core', '--surface-run', out/'staged-units']
        else:
            script = 'lexical_count.py'
            arguments = ['--selector-run', out/'selector', '--explicit-run', out/'explicit']
            if edition == 'direct':
                arguments.extend(['--direct-core-run', out/'core'])
        output = out / 'account.json'
        command = [*python_command(), study/'surface/authoring/operations'/script, *arguments, '--output', output]
        subprocess.run(command, cwd=study, check=True, stdout=subprocess.DEVNULL)
    result = json.loads(output.read_text())
    for key in ('counts', 'context', 'shared_paths', 'authored_core', 'authored_surface'):
        if result[key] != original[key]:
            raise ValueError(f'{name}: original {key} differs')
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--original', action='store_true')
    parser.add_argument('--case', choices=RECORDS, action='append')
    parser.add_argument('--tokenizer-env', type=Path, default=os.environ.get('VIVE_BENCH_TOKEN_ENV'))
    parser.add_argument('--artifacts', type=Path)
    args = parser.parse_args()
    select_environment(args.tokenizer_env)
    cases = args.case or (list(RECORDS) if args.original else ['direct'])
    with (nullcontext(args.artifacts) if args.artifacts else TemporaryDirectory(prefix='vive-lexical-account-')) as tmp:
        directory = Path(tmp).resolve()
        directory.mkdir(parents=True, exist_ok=True)
        result = {name: recount(name, directory/name) for name in cases}
        (directory/'result.json').write_text(json.dumps(result, indent=2)+'\n')
        print(json.dumps({name:row['counts'] for name,row in result.items()}, indent=2))


if __name__ == '__main__':
    main()
