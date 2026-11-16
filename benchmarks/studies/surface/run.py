#!/usr/bin/env python3
"""Run one bounded Surface performance study and emit its measurements as JSON."""
import argparse
import json
import os
from pathlib import Path
import shutil
import platform
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = Path(os.environ.get('VIVE_BENCH_CHECKOUT', HERE.parents[2])).resolve()
sys.path.insert(0, str(HERE.parents[2]))
from benchmarks.tokenizer import select_environment

sys.path[:0] = [str(HERE), str(ROOT)]
from accounting import (PROTOCOLS, agent_receipts, authoring, byte_spelling, context_delivery,
                        edits, outcome_inference, protocol)
from benchmarks.studies.surface.compiler import frontend, module_edits
from module_graph.study import module_graph
from native import av1, byte_batch, exports, layouts, provider, provider_edits, slot_pressure, terminal_sharing


def main():
    studies = {'frontend': frontend, 'module-edits': module_edits, 'module-graph': module_graph,
               'authoring': authoring, 'edits': edits, 'agent-receipts': agent_receipts,
               'provider': provider, 'exports': exports, 'av1': av1, 'layouts': layouts,
               'provider-edits': provider_edits, 'terminal-sharing': terminal_sharing, 'protocol': protocol,
               'slot-pressure': slot_pressure, 'byte-batch': byte_batch, 'inference': outcome_inference,
               'byte-spelling': byte_spelling, 'context-delivery': context_delivery}
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('study', choices=studies)
    parser.add_argument('--protocol', choices=PROTOCOLS)
    parser.add_argument('--tokenizer-env', type=Path, default=os.environ.get('VIVE_BENCH_TOKEN_ENV'))
    parser.add_argument('--rounds', type=int, help='timing samples per treatment')
    if sys.argv[1:2] in (['provider'], ['provider-edits']):
        parser.add_argument('--full', action='store_true', help='run both original fixtures and three paired rounds')
    parser.add_argument('--core-tools', type=Path, default=os.environ.get('VIVE_CORE_TOOLS', ROOT/'core/.lake/build/bin'))
    parser.add_argument('--lake', default=os.environ.get('LAKE'))
    parser.add_argument('--clang', default=os.environ.get('CC', shutil.which('clang-18') or 'clang'))
    parser.add_argument('--cxx', default=os.environ.get('CXX', shutil.which('clang++-18') or 'clang++'))
    parser.add_argument('--rustc', default=os.environ.get('RUSTC', 'rustc'))
    parser.add_argument('--artifacts', type=Path, help='keep inputs, outputs and diagnostics in a new directory')
    args = parser.parse_args()
    select_environment(args.tokenizer_env)
    if args.rounds is None:
        args.rounds = 1 if args.study in ('provider', 'provider-edits') and not args.full else 3
    if args.rounds < 1:
        parser.error('--rounds must be positive')
    args.core_tools = args.core_tools.resolve()
    if args.study in ('provider', 'provider-edits', 'terminal-sharing'):
        from benchmarks.build import lake_for
        args.lake = lake_for(ROOT/'core', args.lake)
    os.chdir(ROOT)
    with tempfile.TemporaryDirectory(prefix='vive-surface-bench-') as temporary:
        directory = args.artifacts.resolve() if args.artifacts else Path(temporary).resolve()
        if args.artifacts:
            directory.mkdir(parents=True)
        result = studies[args.study](ROOT, directory, args)
        revision = subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
        print(json.dumps({'study': args.study, 'checkout_revision': revision, 'machine': platform.machine(),
                          'system': platform.system(), 'python': platform.python_version(), **result}, indent=2))


if __name__ == '__main__':
    main()
