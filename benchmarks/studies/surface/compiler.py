"""Measure the native Surface frontend and dependency edits on qualified source files."""
import json
import shutil
from time import perf_counter_ns

from surface.tools import edit
from surface.tools.native_frontend import request


def frontend(root, directory, args):
    corpus = root/'surface/authoring'
    tasks = json.loads((corpus/'tasks.json').read_text())['tasks']
    samples = []
    for task in tasks:
        path = corpus/'surface'/f"{task['id']}.vive"
        for calls in ('inline','shared'):
            reply = request('measure', path=str(path), entry='solve', calls=calls, rounds=args.rounds)
            stages = [('lower-'+calls, 'lowerNs')]
            if calls == 'inline':
                stages += [('parse','parseNs'), ('parse-and-check','loadCheckNs')]
            for stage, field in stages:
                for round_, ns in enumerate(reply[field]):
                    samples.append(dict(task=task['id'], stage=stage, round=round_, calls=1,
                                        elapsed_ns=ns, ns_per_call=ns))
    return dict(scope='Native in-process stage clocks over the same standalone programs. '
                      'The parse and check clocks include the frontend phase named. '
                      'The lowering clocks start from a prepared checked unit.', samples=samples)


def module_edits(root, directory, args):
    corpus = root/'surface/authoring/modules/reuse'
    samples = []
    for form in ('flat', 'modular'):
        checkout = directory/form
        shutil.copytree(corpus/f'surface-{form}', checkout)
        entries = sorted(checkout.glob('client*.vive'))
        provider = checkout/'steps.vive'
        original = provider.read_text() if provider.exists() else None
        original_apis = [request('api', path=str(path), entry='run') for path in entries]
        original_revs = [edit.inspect(path, 'run')['revision'] for path in entries]
        mutations = [('original', original)]
        if original:
            mutations.extend([
                ('private-body', original.replace('Total(n) + Total(k)', 'Total(n) + Total(1)')),
                ('public-domain', original.replace('N = 0..7', 'N = 0..8')),
            ])
        for mutation, updated in mutations:
            if original:
                provider.write_text(updated)
            for count in (1, 2, 8):
                for sample in range(args.rounds):
                    clients = entries[:count]
                    start = perf_counter_ns()
                    apis = [request('api', path=str(path), entry='run') for path in clients]
                    elapsed = perf_counter_ns() - start
                    captures = [edit.source_graph(path, edit.read_source(path)[0]) for path in clients]
                    revs = [edit.source_revision(graph, entry) for graph,entry in captures]
                    assert (apis != original_apis[:count]) == (mutation == 'public-domain')
                    assert (revs != original_revs[:count]) == (mutation != 'original')
                    samples.append(dict(form=form, edit=mutation, clients=count, round=sample,
                        source_files_read=sum(len(graph.source_files()) for graph,_ in captures),
                        changed_apis=sum(a != b for a,b in zip(apis,original_apis)),
                        changed_revisions=sum(a != b for a,b in zip(revs,original_revs)), elapsed_ns=elapsed))
    return dict(scope='Fresh graph loads, checking and exported interface projection through the warm native '
                      'frontend, including request transport. Captured source closures and edit revisions '
                      'are observed after the timing.', samples=samples)
