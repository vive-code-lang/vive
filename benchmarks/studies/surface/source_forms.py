"""Current-source replays of historical authoring cohorts with changed Core fixtures."""
import importlib
import json


def token_counts(text, encodings):
    return {name:len(encoder.encode(text, disallowed_special=())) for name,encoder in encodings.items()}


def count_files(paths, root, encodings):
    files = {str(p.relative_to(root)):token_counts(p.read_text(),encodings) for p in paths}
    return dict(files=files, tokens={name:sum(counts[name] for counts in files.values()) for name in encodings})


def module_forms(root, name, encodings):
    outcome = name in ('module-outcomes','outcome-products')
    cohort = 'outcome-reuse-selected' if outcome else 'static-forwarding'
    record = json.loads((root/f'docs/spec/results/surface-{cohort}-counts.json').read_text())
    base = root/'surface/authoring/modules/outcome-reuse' if outcome else root
    # Both tokenizers saw the same file inventory. Retokenize the present files,
    # which also covers Core spelling changes since the qualified historical run.
    rows = []
    for prefix in record['source_counts']['cl100k_base']:
        arms = {arm:count_files([base/p for p in item['files']],root,encodings)
                for arm,item in prefix['arms'].items()}
        row = dict(clients=prefix['clients'], arms=arms)
        if name == 'outcome-products':
            clients = [counts for path,counts in arms['surface-modular']['files'].items() if path.endswith('.vive') and '/client' in path]
            row['fixed_cost_bound'] = {}
            for tokenizer in encodings:
                free_policy = sum(counts[tokenizer] for counts in clients)
                best_core = min(data['tokens'][tokenizer] for arm,data in arms.items() if arm.startswith('core'))
                row['fixed_cost_bound'][tokenizer] = dict(surface_with_free_policy=free_policy,
                    best_core=best_core, conditional_ratio=free_policy/best_core)
        rows.append(row)
    return dict(scope='Current complete source files from the original matched cohort. The outcome-products bound makes only the shared Surface policy free. It is a conditional source bound.', rows=rows)


def resource_forwarders(root, name, encodings):
    folder = root/'surface/tests/modules'
    provider = root/'surface/tests/resources/nested/library.vive'
    rows = []
    for arm in ('alias','explicit'):
        own = [folder/'resource-forwarders'/f'{arm}.vive',folder/'resource-forwarders'/f'bridge-{arm}.vive']
        shared = [folder/'resources'/f for f in ('worker.vive','mirror.vive')]
        rows.append(dict(arm=arm, client_and_bridge=count_files(own,root,encodings),
                         complete=count_files([*own,*shared,provider],root,encodings)))
    return dict(scope='Current complete client, forwarding bridge, shared workers and common Core provider in the original resource workload.', rows=rows)


def outcome_routing(root, name, encodings):
    original = importlib.import_module('surface.authoring.outcome-routing.count')
    rows = []
    for workload, path in original.SURFACE.items():
        source = path.read_text()
        rows.append(dict(workload=workload, form='existing', tokens=token_counts(source,encodings)))
        for form in ('expression','policy'):
            replacement = (original.HERE/f'{workload}-{form}.txt').read_text()
            candidate, substitutions = original.COMBINE.subn(lambda _: replacement, source)
            assert substitutions == 1, workload
            rows.append(dict(workload=workload, form=form, tokens=token_counts(candidate,encodings)))
    control = count_files([root/'surface/authoring/resources/nested/core-helper.vive'],root,encodings)
    return dict(scope='The original combine-body substitutions applied to current complete source. Expression and policy spellings remain source-only sketches. The checked-close Core helper is the authored control for the nested case.',
                rows=rows, nested_core=control)
