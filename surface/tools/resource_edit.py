"""Provider-bound one-body edits with checked Source/provider revalidation."""
from dataclasses import dataclass
import json
from pathlib import Path

from surface.compiler.core_calls import CoreLibrary
from surface.compiler.failure_scopes import _Parser
from surface.compiler.frontend import Diagnostic, Token, PROFILE
from surface.compiler.modules import Graph, Module
from surface.compiler.profiles import DEFAULT_SOURCE_PROFILE, SourceProfile
from surface.tools import edit, provider_snapshot


def selected_span(root, entry):
    fn = root.functions.get(entry)
    if fn is None or fn.body is None or fn.body_span is None:
        raise edit.EditError('E_ENTRY', 'select a root Surface function with a brace-delimited body')
    return edit.span_offsets(root.text, fn.body_span)


def bound_revision(graph, root, provider):
    manifest = json.dumps([edit.source_revision(graph, root), provider.revision],
                          separators=(',', ':')).encode()
    return edit.revision(b'vive-provider-bound-edit-v1\0' + manifest)


def boundary(provider):
    return dict(profile=PROFILE, experiment='provider-bound-edit-v1',
        revision_scope='surface-source-graph-and-core-provider-closure',
        provider_revision=provider.revision, core_admission='not-run',
        boundaries=dict(public_editor='unchanged', source='one root body only',
            provider='checked source declarations; no provider operation executed',
            unbound='compiler, foreign implementations, tests and intent',
            publication='single-file replace; noncooperating writers may race final checks'))


@dataclass
class _InspectionObservation:
    """Private staged inspection; legacy provider/reply values remain mutable."""
    graph: Graph
    root: Module
    provider: provider_snapshot.ProviderSnapshot
    reply: dict
    checked_source_profile: str | None = None
    requested_source: str | None = None


def inspect(path, entry, provider, *, lake=None, recheck='checked', core_query='interpreted',
            include_context=False):
    if recheck not in ('checked', 'sources'):
        raise ValueError('provider recheck must be checked or sources')
    if core_query not in ('interpreted', 'compiled'):
        raise ValueError('Core declaration engine must be interpreted or compiled')
    if type(include_context) is not bool:
        raise ValueError('selected inspection context must be explicitly true or false')
    observation = _capture_inspection(path, entry, provider, lake=lake, core_query=core_query,
                                      include_context=include_context)
    return _finish_inspection(observation, lake=lake, recheck=recheck, core_query=core_query)


def _capture_inspection(path, entry, provider, *, lake=None, core_query='interpreted',
                        include_context=False):
    """Capture and render once; the reply still needs final freshness checks."""
    requested_source = str(Path(path).absolute())
    graph, root, span = _prepare_inspection(path, entry)
    captured = provider_snapshot.capture(provider, lake=lake, engine=core_query)
    return _check_inspection(graph, root, span, entry, captured, include_context=include_context,
                             requested_source=requested_source)


def _prepare_inspection(path, entry):
    """Own the ordinary source graph and selected body before any provider query."""
    path = Path(path)
    data, _ = edit.read_source(path)
    graph, root = edit.source_graph(path, data)
    return graph, root, selected_span(root, entry)


def _check_inspection(graph, root, span, entry, captured, *, include_context=False,
                      requested_source=None):
    """Check/render the prepared source with an owned provider; do not finalize."""
    start, end = span
    result = dict(entry=entry, revision=bound_revision(graph, root, captured),
                  body=root.text[start:end], **boundary(captured))
    checked_source_profile = None
    try:
        checked = graph.check(root, CoreLibrary.for_source(captured.entry, captured.interface))
        checked_source_profile = checked.source_profile.value
        result['validation'] = 'surface-check-passed'
        result['profile'] = checked.interface_profile((checked.functions[entry],))
        if include_context:
            from surface.tools.context import describe
            selected = describe(checked, entry)
            selected['boundaries']['revision'] = (
                'enclosing combined source revision; compiler, foreign implementations, tests and intent unbound')
            result.update(context_status='checked-signatures', context=selected)
    except Diagnostic as error:
        result.update(validation='surface-check-failed', diagnostic=error.record())
        if include_context:
            result['context_status'] = 'unavailable-surface-check-failed'
    return _InspectionObservation(graph, root, captured, result, checked_source_profile,
                                  str(graph.entry) if requested_source is None else requested_source)


def _finish_inspection(observation, *, lake=None, recheck='checked', core_query='interpreted'):
    """Return the staged reply only after the existing provider/source checks."""
    observation.provider.require_current(lake=lake, mode=recheck, engine=core_query)
    if not observation.graph.unchanged():
        raise edit.EditError('E_STALE', 'Surface source changed during inspection')
    return observation.reply


def apply(path, entry, expected, body, provider, *, lake=None, recheck='checked', core_query='interpreted'):
    if recheck not in ('checked', 'sources'):
        raise ValueError('provider recheck must be checked or sources')
    if core_query not in ('interpreted', 'compiled'):
        raise ValueError('Core declaration engine must be interpreted or compiled')
    path = Path(path)
    fragment = _Parser(body, allow_imports=True,
                       experimental_byte_views=DEFAULT_SOURCE_PROFILE is SourceProfile.READONLY_BYTES)
    fragment.block()
    fragment.take('<eof>')
    with edit.edit_lock():
        data, info = edit.read_source(path)
        graph, root = edit.source_graph(path, data)
        start, end = selected_span(root, entry)
        captured = provider_snapshot.capture(provider, lake=lake, engine=core_query)
        if bound_revision(graph, root, captured) != expected:
            raise edit.EditError('E_STALE', 'Surface or Core source changed; inspect again')
        updated = (root.text[:start] + body + root.text[end:]).encode('utf-8')
        new_graph = Graph(path, source=updated.decode('utf-8'))
        new_root = new_graph.read(new_graph.entry, Token('', 1, 1, new_graph.entry.name))
        checked = new_graph.check(new_root, CoreLibrary.for_source(captured.entry, captured.interface))
        next_revision = bound_revision(new_graph, new_root, captured)

        def verify():
            captured.require_current(lake=lake, mode=recheck, engine=core_query)
            current, current_info = edit.read_source(path)
            if (current != data or (current_info.st_dev, current_info.st_ino, current_info.st_mtime_ns)
                    != (info.st_dev, info.st_ino, info.st_mtime_ns)
                    or not graph.unchanged() or not new_graph.unchanged()):
                raise edit.EditError('E_STALE', 'Surface source changed; edit not published')

        durability = edit.publish(path, updated, info, verify)
        metadata = boundary(captured)
        metadata['profile'] = checked.interface_profile((checked.functions[entry],))
        return dict(status='applied', revision=next_revision, validation='surface-check-passed',
                    **metadata, **durability)
