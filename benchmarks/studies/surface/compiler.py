"""Measure normal scalar compilation and dependency edits on qualified sources."""
import json
import shutil
from time import perf_counter_ns

from surface.compiler.frontend import Checked, Emitter, Parser
from surface.compiler.model import Token
from surface.compiler.modules import Graph, load
from surface.compiler.shared import emit_shared
from surface.tools import edit


def frontend(root, directory, args):
    corpus = root/'surface/authoring'
    tasks = json.loads((corpus/'tasks.json').read_text())['tasks']
    samples = []
    for task in tasks:
        source = (corpus/'surface'/f"{task['id']}.vive").read_text()
        checked = Checked(source)
        for stage, operation in [
            ('parse', lambda: Parser(source).parse()),
            ('parse-and-check', lambda: Checked(source)),
            ('lower-inline', lambda: Emitter(checked).program_export('solve')),
            ('lower-shared', lambda: emit_shared(checked, 'solve')),
        ]:
            operation()  # Warm imports and interpreter specializations.
            for sample in range(args.rounds):
                start = perf_counter_ns()
                for _ in range(16):
                    result = operation()
                duration = perf_counter_ns() - start
                row = dict(task=task['id'], stage=stage, round=sample, calls=16,
                           elapsed_ns=duration, ns_per_call=duration/16)
                if stage.startswith('lower'):
                    core, mapping = result
                    row.update(core_bytes=len(core.encode()), mapped_instructions=len(mapping))
                samples.append(row)
    return dict(scope='Warm in-process parser, parser plus checker, and lowering of prechecked inputs.',
                samples=samples)


def module_edits(root, directory, args):
    corpus = root/'surface/authoring/modules/reuse'
    samples = []
    for form in ('flat', 'modular'):
        checkout = directory/form
        shutil.copytree(corpus/f'surface-{form}', checkout)
        entries = sorted(checkout.glob('client*.vive'))
        provider = checkout/'steps.vive'
        original = provider.read_text() if provider.exists() else None
        original_apis = [load(path).api('run') for path in entries]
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
                    start = perf_counter_ns()
                    checked = []
                    files_read = 0
                    for path in entries[:count]:
                        graph = Graph(path)
                        entry = graph.read(graph.entry, Token('', 1, 1, graph.entry.name))
                        checked.append(graph.check(entry, None))
                        files_read += len(graph.files)
                    elapsed = perf_counter_ns() - start
                    apis = [program.api('run') for program in checked]
                    revs = [edit.inspect(path, 'run')['revision'] for path in entries[:count]]
                    assert (apis != original_apis[:count]) == (mutation == 'public-domain')
                    assert (revs != original_revs[:count]) == (mutation != 'original')
                    samples.append(dict(form=form, edit=mutation, clients=count, round=sample,
                        source_files_read=files_read,
                        changed_apis=sum(a != b for a,b in zip(apis,original_apis)),
                        changed_revisions=sum(a != b for a,b in zip(revs,original_revs)), elapsed_ns=elapsed))
    return dict(scope='Fresh graph loads in a warm process for one, two and eight clients. Includes parsing, linking and checking. API and edit revision observations follow the timed load.',
                samples=samples)
