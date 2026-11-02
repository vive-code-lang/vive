"""Measure complete source and edit exchanges, and replay retained agent usage."""
import importlib
import json
from pathlib import Path
import subprocess
import sys

from benchmarks.tokenizer import load_tokenizer, python_command
from source_forms import module_forms, outcome_routing, resource_forwarders


def read(path):
    return json.loads(path.read_text())


def encoders():
    tiktoken = load_tokenizer()
    if tiktoken.__version__ != '0.12.0':
        raise SystemExit('Install the historical tokenizers with pip install -r surface/authoring/requirements.txt')
    return {name:tiktoken.get_encoding(name) for name in ('cl100k_base', 'o200k_base')}


def authoring(root, directory, args):
    corpus = root/'surface/authoring'
    encodings = encoders()
    cases = {}
    for task in read(corpus/'tasks.json')['tasks']:
        name = task['id']
        cases[name] = {arm:[corpus/arm/(name+'.vive')] for arm in ('surface', 'core')}
    results = root/'docs/spec/results'
    for stem in ('vector', 'collection-instance'):
        record = read(results/f'surface-{stem}-counts.json')
        cases[stem] = {arm:[root/path for path in paths] for arm,paths in record['authored_paths'].items()}
    for stem in ('resource-reuse-source', 'opaque-resource-source'):
        record = read(results/f'surface-{stem}.json')
        files = record['counts']['cl100k_base']['files']
        cases[stem] = {path: [root/path] for path in files}
    # Preserve both authored clients and adapters in the operation comparison.
    for stem in ('operation-body', 'operation-continuation'):
        record = read(results/f'surface-{stem}-counts.json')
        cases[stem] = {arm:[root/path, root/record['adapter_paths'][arm]]
                       for arm,path in record['client_paths'].items()}
    research = root/'docs/research/results'
    lexical = read(research/'direct-lexical-source-counts.json')
    cases['direct-lexical-read'] = {'core':[root/lexical['authored_core']],
        **{Path(p).stem:[root/p] for p in lexical['authored_surface']}}
    staged = read(research/'staged-operation-source-counts.json')
    cases['staged-read'] = {'surface':[root/p for p in staged['authored_surface']],
                            'core':[root/staged['authored_core']]}
    nested = read(results/'surface-nested-helper-counts.json')
    cases['nested-resource'] = {arm:[root/path] for arm,path in nested['source_paths'].items()
                                if path.endswith('.vive') and arm != 'shared_provider'}
    header = root/'surface/tests/libraries/borrowed-bytes/av1/costs'
    cases['obu-header'] = {'surface':[header/'program.vive'], 'core':[header/'control.vive']}
    for n in (1,2,8):
        family = corpus/'modules/reuse'
        arms = {}
        for arm in ('surface-flat', 'surface-modular', 'core-flat', 'core-modular'):
            paths = [family/arm/f'client{i}.vive' for i in range(1,n+1)]
            if arm.endswith('modular'):
                paths.append(family/arm/('steps.vive' if arm.startswith('surface') else 'library.vive'))
            arms[arm] = paths
        cases[f'module-{n}-clients'] = arms
    rows = []
    for case, arms in cases.items():
        for arm, paths in arms.items():
            texts = [p.read_text() for p in paths]
            rows.append(dict(case=case, arm=arm, files=[str(p.relative_to(root)) for p in paths],
                bytes=sum(len(s.encode()) for s in texts),
                tokens={name:sum(len(enc.encode(s, disallowed_special=())) for s in texts)
                        for name,enc in encodings.items()}))
    return dict(scope='Complete independently authored files counted individually. Module totals include each shared file once. Operation totals include their adapter. The common provider, driver and observer remain outside both arms.', rows=rows)


def edits(root, directory, args):
    from surface.tools import context
    encodings = encoders()
    report_path = directory/'edit.json'
    subprocess.run([*python_command(), root/'surface/authoring/edit_cost.py', '--report', report_path],
                   check=True, stdout=subprocess.DEVNULL)
    edit_report = read(report_path)
    rows = []
    corpus = root/'surface/authoring/modules/reuse/surface-modular'
    for path in sorted(corpus.glob('client*.vive')):
        for fmt in ('source', 'structured', 'auto'):
            value = context.inspect(path, 'run', dependencies=True, output_format=fmt)
            # All replies contain the selected entry and the body of its reachable helper.
            wire = context.serialized(value)
            rows.append(dict(client=path.name, format=fmt, bytes=len(wire.encode()),
                tokens={name:len(enc.encode(wire)) for name,enc in encodings.items()}))
    return dict(scope='Identical six validated body edits using the original named and text request protocol. Dependency context rows measure each complete checked reply for eight actual clients.',
                edits=[dict(task=row['id'], observations={mode:data['tokens']
                       for mode,data in row['observations'].items()}) for row in edit_report['tasks']],
                context_replies=rows)


def agent_receipts(root, directory, args):
    results = root/'docs/spec/results'
    scalar = importlib.import_module('surface.authoring.agent-pilot.retain')
    # Resource records share the scalar evidence pool format; each has a single root.
    cohorts = [('scalar-first', 'surface-agent-pilot-first'), ('scalar-corrected', 'surface-agent-pilot-corrected'),
               ('scalar-repairs', 'surface-agent-repairs'), ('resource-diagnostic', 'surface-resource-agent-diagnostic'),
               ('resource-stopped-v2', 'surface-resource-agent-stopped-v2')]
    rows = []
    for study, stem in cohorts:
        record = read(results/(stem+'.json'))
        expanded = scalar.expand({'records':record.get('records', record.get('record')), 'pool':record['pool']})
        cohort = expanded.get('cohort', expanded)
        for task in cohort['tasks']:
            attempts = task['attempts']
            usage = [a['usage'] for a in attempts]
            rows.append(dict(study=study, source=cohort['source'], task=task['id'], language=task['language'],
                accepted=task['accepted'], requests=len(attempts),
                first_submission_success=bool(attempts and attempts[0].get('grade',{}).get('accepted')),
                stages=[a.get('grade',{}).get('stage') for a in attempts],
                usage_complete=all(a['complete'] for a in usage),
                known_provider_tokens=sum(a['total'] for a in usage if a['complete'])))
    return dict(scope='Recomputed from original per-attempt provider usage and grades, including failed attempts. The first scalar cohort had a grader defect. Resource v2 stopped on a provider refusal. Cohorts remain separate.',
                rows=rows)


# Original protocols that read their own pinned inputs can run unchanged.
# Source cohorts with changed Core spellings reuse their original inventory.
SCRIPTS = {
    'operation-context': ('operations/context_count.py', ()),
    'operation-context-rows': ('operations/context_rows_count.py', ()),
    'operation-settlement': ('operations/settlement_count.py', ('--result-row',)),
    'operation-named-results': ('operations/settlement_count.py', ('--named-results',)),
    'operation-positional-results': ('operations/settlement_count.py', ()),
    'operation-provider-scope': ('operations/settlement_count.py', ('--provider-scoped',)),
    'stored-choice': ('operations/stored_choice_count.py', ()),
}
RECOUNTS = {
    'module-forwarders': module_forms, 'module-outcomes': module_forms, 'outcome-products': module_forms,
    'resource-forwarders': resource_forwarders, 'outcome-routing': outcome_routing,
}
PROTOCOLS = sorted(SCRIPTS.keys() | RECOUNTS.keys())


def protocol(root, directory, args):
    if not args.protocol:
        raise SystemExit('--protocol selects the original bounded accounting study')
    if args.protocol in RECOUNTS:
        encodings = encoders()
        return RECOUNTS[args.protocol](root, args.protocol, encodings)
    script, options = SCRIPTS[args.protocol]
    report = directory/'report.json'
    subprocess.run([*python_command(), root/'surface/authoring'/script, *options, '--output', report],
                   check=True, stdout=subprocess.DEVNULL)
    return dict(scope='Original source/context accounting protocol on its qualified bounded cohort.',
                protocol=args.protocol, report=read(report))


def outcome_inference(root, directory, args):
    encoders()
    report = directory/'inference.json'
    subprocess.run([*python_command(), root/'surface/authoring/outcome_inference.py', '--report',report,'--check-cost'],
                   check=True, stdout=subprocess.DEVNULL)
    return dict(scope='Original explicit versus inferred copyable outcomes. Compare exact inline/shared Core for five entries, complete source tokens, and warm in-process checker CPU.', report=read(report))


def byte_spelling(root, directory, args):
    encoders()
    study = importlib.import_module('surface.tests.libraries.borrowed-bytes.syntax.source_costs')
    return dict(scope='Original whole-source spellings for read-only byte access. Candidate spellings are counted independently of compiler admission.', report=study.measure())


def context_delivery(root, directory, args):
    study = importlib.import_module('surface.authoring.context-reuse.screen')
    encodings = encoders()
    family = root/'surface/authoring/modules/reuse'
    rows = []
    for arm, provider_name in [('surface-modular','steps.vive'),('core-modular','library.vive')]:
        folder = family/arm
        # Reuse the same module for two requests, then switch clients. The
        # original encoder/decoder accounts for both changes and removals.
        clients = ['client1.vive','client1.vive','client2.vive']
        for mode in ('snapshot','delta','patch'):
            before = None
            events = []
            for client in clients:
                files = {p:(folder/p).read_text() for p in (client,provider_name)}
                request,reply = study.encode(mode,before,files,[client])
                restored = study.reconstruct(mode,before,reply)
                assert restored == files
                wire = study.compact(request)+study.compact(reply)
                # Requests and replies are separate tokenizer boundaries.
                counts = {name:len(e.encode(study.compact(request)))+len(e.encode(study.compact(reply)))
                          for name,e in encodings.items()}
                events.append(dict(client=client, bytes=len(wire.encode()), tokens=counts))
                before = restored
            rows.append(dict(arm=arm, mode=mode, events=events))
    return dict(scope='Cold snapshot, repeated request and client switch on actual shared Surface and Core modules. Each original delivery protocol reconstructs the full source before accounting for the next request.', rows=rows)
