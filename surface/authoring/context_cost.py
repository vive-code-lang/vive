#!/usr/bin/env python3
"""Count deterministic context retrieval, including requested body expansions.

Not an agent study or a claim that signatures suffice for an arbitrary edit.
"""
import argparse
import json
from pathlib import Path
import statistics
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from surface.tools import context, edit
from surface.tools.core_interface import ProviderSource
from surface.tools.core_interface import query

# Include every scalar source-pilot task, plus existing private policy/helper
# shapes. These are development selections, not held-out or agent-chosen tasks.
TASKS = [dict(id=name, path=f'surface/authoring/surface/{name}.vive',
              entry='inc' if name == 'compose' else 'solve', expand=[])
         for name in ('triangle','difference','clamp','implication','tariff','compose')] + [
    dict(id='policy-join', path='surface/tests/parameters/program.vive', entry='join', expand=[]),
    dict(id='event-project', path='surface/tests/parameters/program.vive', entry='project_event', expand=[]),
    dict(id='combine-and-policy', path='surface/tests/parameters/program.vive', entry='combine', expand=['join']),
    dict(id='retained-reader', path='surface/tests/resources/loops/program.vive', entry='scan', expand=['ready'],
         library='surface/tests/resources/loops/provider.vive'),
    dict(id='uncertain-observation', path='surface/tests/resources/commit-ticket/program.vive', entry='observe', expand=[],
         library='surface/tests/resources/commit-ticket/provider.vive'),
    dict(id='nested-owner-helper', path='surface/tests/resources/helpers/program.vive', entry='inspect', expand=['checked_work'],
         library='surface/tests/resources/owned/library.vive',
         library_dependencies=['surface/tests/resources/exit-policy-foreign.vive']),
]


def serialized(value):
    return json.dumps(value, separators=(',', ':'), ensure_ascii=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lake', required=True)
    parser.add_argument('--report', type=Path, required=True)
    parser.add_argument('--dependencies', action='store_true', help='compare one dependency-complete request per task')
    args = parser.parse_args()
    import tiktoken
    encodings = {n:tiktoken.get_encoding(n) for n in ('cl100k_base','o200k_base')}
    report = dict(status='running', passed=False,
        git_base=subprocess.check_output(['git','rev-parse','HEAD'],cwd=ROOT,text=True).strip(),
        tokenizer=f'tiktoken {tiktoken.__version__}', tasks=[],
        strategy='reachable-bodies' if args.dependencies else 'incremental-expansion')
    def save():
        args.report.parent.mkdir(parents=True,exist_ok=True)
        args.report.write_text(json.dumps(report,indent=2)+'\n')
    save()
    try:
        for task in TASKS:
            path = ROOT/task['path']; source = path.read_bytes(); library = None; common = ''
            if task.get('library'):
                library_path = ROOT/task['library']; common = library_path.read_text()
                for dependency in task.get('library_dependencies', []):
                    common += '\n' + (ROOT/dependency).read_text()
                library = ProviderSource(library_path, query(library_path, lake=args.lake))
            # The strong control returns exact source + revision without adding
            # the candidate's derived metadata to inflate its token count.
            full = [dict(command='read', source=task['path']),
                    dict(revision=edit.revision(source), source=source.decode('utf-8'))]
            selected = []
            expansions = [[]] if args.dependencies else [[], *[task['expand'][:i+1] for i in range(len(task['expand']))]]
            for expansion in expansions:
                request = dict(command='context', source=task['path'], entry=task['entry'])
                if expansion: request['expand'] = expansion
                if task.get('library'): request['core_library'] = task['library']
                if args.dependencies: request['dependencies'] = True
                reply = context.inspect(path, task['entry'], expansion, library, args.dependencies)
                assert reply['revision'] == edit.revision(source)
                if args.dependencies:
                    assert all(reply['functions'][name]['body'].startswith('{') for name in task['expand'])
                selected += [request, reply]
            assert path.read_bytes() == source
            rows = {}
            for name, encoding in encodings.items():
                count = lambda v:len(encoding.encode(serialized(v)))
                a,b = sum(map(count,full)),sum(map(count,selected))
                floor = len(encoding.encode(common))
                rows[name] = dict(full=a, selected=b, ratio=round(b/a,6),
                    first_reply=count(selected[1]), full_reply=count(full[1]),
                    shared_provider_source=floor, cold_full=a+floor, cold_selected=b+floor,
                    cold_ratio=round((b+floor)/(a+floor),6))
            report['tasks'].append(dict(**task, exchanges=len(selected)//2,
                full=full, selected=selected, counts=rows))
            save()
        report.update(status='passed',passed=True,
            medians={n:statistics.median(t['counts'][n]['ratio'] for t in report['tasks']) for n in encodings},
            limits=['Deterministic retrieval of existing development examples; no agent or edit-success study.',
                    'Counts include compact JSON requests and replies, including repeated expansion replies.',
                    'Shared provider source is counted once in cold totals, not treated as free required context.',
                    'Imported fixture provider source is included; builtin storage semantics and foreign C implementations are not.',
                    'Provider transport framing, tool schemas, teaching, reasoning, repairs and compiler query logs are excluded.',
                    'Signatures are not behavior/effect summaries; additional intent, tests and provider implementation may be needed.',
                    'Both treatments retrieve Surface; neither source/Core nor whole-agent 2x acceptance follows.'])
    except Exception as error:
        report.update(status='failed',passed=False,error=str(error));raise
    finally: save()
    print(json.dumps(dict(status=report['status'],tasks=len(report['tasks']),medians=report['medians'])))


if __name__ == '__main__': main()
