"""One fresh-process inspect/apply sample; no agent or optimization is implied."""
import json
import os
from pathlib import Path
import resource
import sys
import time
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from surface.tools import provider_snapshot, resource_edit


def cpu():
    own = resource.getrusage(resource.RUSAGE_SELF)
    children = resource.getrusage(resource.RUSAGE_CHILDREN)
    return own.ru_utime + own.ru_stime + children.ru_utime + children.ru_stime


def main():
    name, directory = sys.argv[1:3]
    recheck = sys.argv[3] if len(sys.argv) >= 4 else 'checked'
    engine = sys.argv[4] if len(sys.argv) == 5 else 'interpreted'
    tasks = json.loads(Path(__file__).with_name('tasks.json').read_text())
    task = tasks[name]
    os.chdir(directory)
    source, provider = Path('client.vive'), Path('provider.vive')
    original = source.read_text()
    captures, snapshots = [], []
    def timed(capture, kind):
        def run(*args, **kwargs):
            started = time.perf_counter_ns(); used = cpu()
            result = capture(*args, **kwargs)
            captures.append(dict(kind=kind, engine=kwargs.get('engine', 'interpreted'),
                wall_ns=time.perf_counter_ns()-started, cpu_seconds=cpu()-used))
            snapshots.append(result)
            return result
        return run

    inspection_request = dict(operation='inspect', source='client.vive', entry=task['entry'],
                              provider='provider.vive', recheck=recheck, core_query=engine)
    started = time.perf_counter_ns(); used = cpu()
    with patch.object(provider_snapshot, 'capture', timed(provider_snapshot.capture, 'checked')), \
         patch.object(provider_snapshot, 'capture_sources', timed(provider_snapshot.capture_sources, 'sources')):
        before = resource_edit.inspect(source, task['entry'], provider, recheck=recheck, core_query=engine)
        assert before['validation'] == 'surface-check-passed'
        assert before['body'].count(task['old']) == 1
        body = before['body'].replace(task['old'], task['new'])
        application_request = dict(operation='apply', source='client.vive', entry=task['entry'],
                                   expected=before['revision'], body=body, provider='provider.vive',
                                   recheck=recheck, core_query=engine)
        reply = resource_edit.apply(source, task['entry'], before['revision'], body, provider,
                                    recheck=recheck, core_query=engine)
    elapsed, used = time.perf_counter_ns()-started, cpu()-used
    assert len(captures) == 4
    assert [c['kind'] for c in captures] == ['checked', recheck, 'checked', recheck]
    assert all(c['engine'] == engine for c in captures)
    assert reply['status'] == 'applied' and reply['core_admission'] == 'not-run'
    assert source.read_text() == original.replace(before['body'], body, 1)
    assert all(s.revision == snapshots[0].revision for s in snapshots)
    assert original.count(before['body']) == 1
    record = dict(editor_wall_ns=elapsed, editor_cpu_seconds=used, captures=captures,
        other_editor_wall_ns=elapsed-sum(c['wall_ns'] for c in captures),
        other_editor_cpu_seconds=used-sum(c['cpu_seconds'] for c in captures),
        exchange=[inspection_request, before, application_request, reply],
        source_context={'client.vive': original},
        provider_context={os.path.relpath(path, provider.resolve().parent): text
                          for path, text in snapshots[0].sources},
        extra_context=(ROOT/task['additional_context']).read_text() if task.get('additional_context') else '')
    print(json.dumps(record, separators=(',', ':'), ensure_ascii=False))


if __name__ == '__main__':
    main()
