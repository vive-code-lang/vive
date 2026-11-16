#!/usr/bin/env python3
"""Count qualified forwarding source and exact checked context exchanges."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

import tiktoken

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
OLD = HERE.parent/'outcome-reuse'
EVIDENCE = ROOT/'docs/spec/results/surface-static-forwarding.json'
CONTROLS = ROOT/'docs/spec/results/surface-outcome-reuse-selected-counts.json'
sys.path.insert(0, str(ROOT))
from surface.tools.native_frontend import request as frontend_request
from surface.tests.modules.forwarders.evidence import validate
from surface.tools import context


def git(*args):
    return subprocess.check_output(['git', *args], cwd=ROOT, text=True).strip()


def serialized(value):
    return json.dumps(value, separators=(',', ':'), ensure_ascii=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    assert tiktoken.__version__ == '0.12.0'
    evidence = json.loads(EVIDENCE.read_text()); validate(evidence)
    control = json.loads(CONTROLS.read_text())
    sources, qualifications = {}, dict(control['arm_qualifications'])
    for arm, qualification in qualifications.items():
        sources[arm] = sorted((OLD/arm).glob('*.vive'))
        for path in sources[arm]:
            assert path.read_bytes() == subprocess.check_output(['git', 'show',
                qualification['execution_source']+':'+path.relative_to(ROOT).as_posix()], cwd=ROOT)
    policy = OLD/'surface-modular/policy.vive'
    for arm in ('qualified-name', 'direct-name'):
        sources[arm] = [policy, *sorted((HERE/arm).glob('*.txt'))]
        qualifications[arm] = dict(execution_source=evidence['execution_source'],
            core_tools_built_from=evidence['core_tools_built_from'], evidence=EVIDENCE.relative_to(ROOT).as_posix())
        for path in sources[arm]:
            assert path.read_bytes() == subprocess.check_output(['git', 'show',
                evidence['execution_source']+':'+path.relative_to(ROOT).as_posix()], cwd=ROOT)
    paths = {*[p for files in sources.values() for p in files], EVIDENCE, CONTROLS,
        HERE/'count.py', HERE/'ACCOUNTING.md', ROOT/'surface/tests/modules/forwarders/evidence.py',
        *(ROOT/'core/Vive/Surface').rglob('*.lean'), ROOT/'surface/tools/context.py', ROOT/'surface/tools/edit.py'}
    inputs = sorted(p.relative_to(ROOT).as_posix() for p in paths)
    subprocess.check_output(['git', 'ls-files', '--error-unmatch', '--', *inputs], cwd=ROOT)
    assert subprocess.run(['git', 'diff', '--quiet', 'HEAD', '--', *inputs], cwd=ROOT).returncode == 0
    base = git('rev-parse', 'HEAD')
    encodings = {name:tiktoken.get_encoding(name) for name in ('cl100k_base', 'o200k_base')}
    source_counts, exchanges = {}, []
    for name, encoding in encodings.items():
        rows = []
        for count in (1, 2, 8):
            arms = {}
            for arm, files in sources.items():
                clients = [next(p for p in files if p.stem==f'client{n}') for n in range(1, count+1)]
                shared = [p for p in files if not p.stem.startswith('client')]
                tokens = lambda p: len(encoding.encode(p.read_text(), disallowed_special=()))
                setup = sum(map(tokens, shared)); own = list(map(tokens, clients))
                arms[arm] = dict(unique_project_tokens=setup+sum(own),
                    uncached_cold_total=count*setup+sum(own), shared_tokens=setup,
                    per_client_cold_tokens=[setup+n for n in own],
                    files=[p.relative_to(ROOT).as_posix() for p in [*shared, *clients]])
            best = {model:min(data[model] for arm, data in arms.items() if arm.startswith('core-'))
                    for model in ('unique_project_tokens', 'uncached_cold_total')}
            rows.append(dict(clients=count, arms=arms, strongest_core=best,
                forwarding_core_ratios={arm:{model:arms[arm][model]/best[model] for model in best}
                                        for arm in ('qualified-name', 'direct-name')}))
        source_counts[name] = rows
    for arm in ('qualified-name', 'direct-name'):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory); (root/'policy.vive').write_bytes(policy.read_bytes())
            for client in range(1, 9):
                path = root/f'client{client}.vive'
                path.write_bytes((HERE/arm/f'client{client}.txt').read_bytes())
                api = frontend_request('api',path=str(path),entry='run')
                assert frontend_request('api',path=str(path)) == evidence['runs']['clang']['apis'][f'{arm}-{client}']
                replies = {form:context.inspect(path, 'run', dependencies=True, output_format=form)
                           for form in ('structured', 'source', 'auto')}
                selected = context.inspect(path, 'run')
                structured = replies['structured']; revision = structured['revision']
                captured_files = edit.source_graph(path,path.read_bytes())[0].sources()
                assert replies['source']['files'] == captured_files
                assert all(reply['revision']==revision for reply in [*replies.values(), selected])
                assert set(structured['functions']) == {'run', 'policy.combine'}
                assert structured['functions']['run']['declaration'] == path.read_text().splitlines()[-1]
                assert structured['functions']['policy.combine']['body'].startswith('{')
                assert 'omitted' in selected['functions']['policy.combine']['body']
                choices = {form:len(serialized(replies[form]).encode()) for form in ('structured','source')}
                choice = 'source' if choices['source'] < choices['structured'] else 'structured'
                assert replies['auto'] == replies[choice]
                with tempfile.TemporaryDirectory() as restored_directory:
                    restored = Path(restored_directory)
                    for filename, text in replies['source']['files'].items():
                        (restored/filename).write_text(text)
                    assert context.inspect(restored/path.name, 'run', dependencies=True) == structured
                request = dict(command='context', source=path.name, entry='run')
                forms = dict(plain_source=[dict(command='read-sources', source=path.name),
                    dict(revision=revision, files=captured_files)],
                    selected_api=[dict(command='api', source=path.name, entry='run'), api],
                    selected_context=[request, selected],
                    reachable_context=[dict(request, dependencies=True), structured])
                for form in ('source', 'auto'):
                    forms[form+'_context'] = [dict(request, dependencies=True, format=form), replies[form]]
                exchanges.append(dict(arm=arm, client=client, auto_format=choice, exchanges=forms))
    context_counts = {}
    for name, encoding in encodings.items():
        rows = []
        for arm in ('qualified-name', 'direct-name'):
            for count in (1, 2, 8):
                selected = [r for r in exchanges if r['arm']==arm and r['client']<=count]
                totals = {form:sum(len(encoding.encode(serialized(r['exchanges'][form]),
                    disallowed_special=())) for r in selected) for form in selected[0]['exchanges']}
                rows.append(dict(arm=arm, clients=count, uncached_request_reply_tokens=totals,
                    behavior_complete_to_plain={form:totals[form]/totals['plain_source']
                        for form in ('reachable_context', 'source_context', 'auto_context')}))
        context_counts[name] = rows
    assert base == git('rev-parse', 'HEAD')
    assert subprocess.run(['git', 'diff', '--quiet', 'HEAD', '--', *inputs], cwd=ROOT).returncode == 0
    report = dict(status='passed', counting_source=base, tracked_inputs_clean=True, inputs=inputs,
        qualifications=qualifications, tokenizer='tiktoken '+tiktoken.__version__, source_counts=source_counts,
        context_counts=context_counts, exchanges=exchanges, minimum_whole_agent_gate_established=False,
        limits=['Qualified visible development workload, not a held-out agent task evaluation.',
            'Unique project source and repeated uncached dependency retrieval are separate accounting models.',
            'Complete source/context bytes are retained; teaching, schemas, framing, reasoning, repairs and cache behavior are unmeasured.',
            'Signature-only replies are not behavior-complete context.',
            'Snapshot reconstruction checks source/context identity, not fresh native execution.',
            'No runtime-performance, binary-size or deployment measurement.'])
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(dict(status='passed', exchanges=len(exchanges), source_counts=source_counts,
                         context_counts=context_counts)))


if __name__ == '__main__':
    main()
