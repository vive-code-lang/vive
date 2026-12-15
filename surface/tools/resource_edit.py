"""Provider-bound one-body edits with checked Source/provider revalidation."""
from dataclasses import dataclass
import json

from surface.tools.authored_source import Graph, Module
from surface.tools.core_interface import provider_engine, query_batch
from surface.tools.json_wire import encode
from surface.tools.native_frontend import Diagnostic
from surface.tools.edit import PROFILE
from surface.tools import edit, provider_snapshot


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


def _reader(recheck, core_query, lake):
    if recheck not in ('checked', 'sources'):
        raise ValueError('provider recheck must be checked or sources')
    engine = provider_engine(core_query, lake)
    if engine not in ('surface', 'interpreted', 'compiled'):
        raise ValueError(f'unknown Core declaration engine {engine!r}')
    return engine


def inspect(path, entry, provider, *additional, lake=None, recheck='checked', core_query=None,
            include_context=False):
    engine = _reader(recheck, core_query, lake)
    if type(include_context) is not bool:
        raise ValueError('selected inspection context must be explicitly true or false')
    with query_batch(engine=engine) as batch:
        query = dict(lake=lake, engine=engine, batch=batch)
        observation = _capture_inspection(path, entry, provider, *additional, include_context=include_context, **query)
        return _finish_inspection(observation, mode=recheck, **query)


def _capture_inspection(path, entry, provider, *additional, include_context=False, **query):
    """Capture and render once; the reply still needs final freshness checks."""
    graph, root, span = _prepare_inspection(path, entry, provider, *additional)
    captured = provider_snapshot.capture_for(graph, **query)
    return _check_inspection(graph, root, span, entry, captured, include_context=include_context)


def _prepare_inspection(path, entry, *providers):
    """Resolve external workers while capturing the original client and body."""
    source = edit.BodySource(path, *providers)
    return source.graph, source.root, source.span(entry)


def _check_inspection(graph, root, span, entry, captured, *, include_context=False):
    """Check/render the prepared source with an owned provider; do not finalize."""
    start, end = span
    result = dict(entry=entry, revision=bound_revision(graph, root, captured),
                  body=root.text[start:end], **boundary(captured))
    checked_source_profile = None
    try:
        checked = graph.selection(entry, captured, include_context=include_context)
        checked_source_profile = checked['profile']
        result['core_admission'] = 'checked'
        result['validation'] = 'surface-check-passed'
        result['profile'] = checked['profile']
        if include_context:
            selected = checked['description']
            selected['boundaries']['revision'] = (
                'enclosing combined source revision; compiler, foreign implementations, tests and intent unbound')
            result.update(context_status='checked-signatures', context=selected)
    except Diagnostic as error:
        result.update(validation='surface-check-failed', diagnostic=error.record())
        if include_context:
            result['context_status'] = 'unavailable-surface-check-failed'
    return _InspectionObservation(graph, root, captured, result, checked_source_profile)


def _finish_inspection(observation, **query):
    """Return the staged reply only after the existing provider/source checks."""
    observation.provider.require_current(**query)
    if not observation.graph.unchanged():
        raise edit.EditError('E_STALE', 'Surface source changed during inspection')
    return encode(observation.reply)


def apply(path, entry, expected, body, provider, *additional, lake=None, recheck='checked', core_query=None):
    engine = _reader(recheck, core_query, lake)
    replacement = edit.BodyReplacement.parse(body)
    with edit.edit_lock(), query_batch(engine=engine) as batch:
        query = dict(lake=lake, engine=engine, batch=batch)
        source = edit.BodySource(path, provider, *additional)
        span = source.span(entry)
        captured = provider_snapshot.capture_for(source.graph, **query)
        if bound_revision(source.graph, source.root, captured) != expected:
            raise edit.EditError('E_STALE', 'Surface or Core source changed; inspect again')
        proposed = source.propose(replacement, span)
        checked = proposed.selection(entry, captured)
        next_revision = bound_revision(proposed, proposed.root, captured)

        def recheck_provider():
            captured.require_current(mode=recheck, **query)

        durability = source.publish(proposed, recheck_provider=recheck_provider)
        metadata = boundary(captured)
        metadata['profile'] = checked['profile']
        metadata['core_admission'] = 'checked'
        return dict(status='applied', revision=next_revision, validation='surface-check-passed',
                    **metadata, **durability)
