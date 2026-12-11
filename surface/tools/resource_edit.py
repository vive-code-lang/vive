"""Provider-bound one-body edits with checked Source/provider revalidation."""
from dataclasses import dataclass
import json

from surface.tools.authored_source import Graph, Module
from surface.tools.json_wire import encode
from surface.tools.native_frontend import Diagnostic
from surface.tools.edit import PROFILE
from surface.tools import edit, provider_snapshot


def selected_span(root, entry):
    return edit.parsed_body_span(root.text, root.functions, entry,
                                 selection_error='select a root Surface function with a brace-delimited body')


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


def _check_options(recheck, core_query):
    if recheck not in ('checked', 'sources'):
        raise ValueError('provider recheck must be checked or sources')
    if core_query not in ('interpreted', 'compiled'):
        raise ValueError('Core declaration engine must be interpreted or compiled')


def inspect(path, entry, provider, *, lake=None, recheck='checked', core_query='interpreted',
            include_context=False):
    _check_options(recheck, core_query)
    if type(include_context) is not bool:
        raise ValueError('selected inspection context must be explicitly true or false')
    observation = _capture_inspection(path, entry, provider, lake=lake, core_query=core_query,
                                      include_context=include_context)
    return _finish_inspection(observation, lake=lake, recheck=recheck, core_query=core_query)


def _capture_inspection(path, entry, provider, *, lake=None, core_query='interpreted',
                        include_context=False):
    """Capture and render once; the reply still needs final freshness checks."""
    graph, root, span = _prepare_inspection(path, entry)
    captured = provider_snapshot.capture(provider, lake=lake, engine=core_query)
    return _check_inspection(graph, root, span, entry, captured, include_context=include_context)


def _prepare_inspection(path, entry):
    """Own the ordinary source graph and selected body before any provider query."""
    source = edit.BodySource(path)
    return source.graph, source.root, selected_span(source.root, entry)


def _check_inspection(graph, root, span, entry, captured, *, include_context=False):
    """Check/render the prepared source with an owned provider; do not finalize."""
    start, end = span
    result = dict(entry=entry, revision=bound_revision(graph, root, captured),
                  body=root.text[start:end], **boundary(captured))
    checked_source_profile = None
    try:
        checked = graph.selection(entry, captured, include_context=include_context)
        checked_source_profile = checked['source_profile']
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


def _finish_inspection(observation, *, lake=None, recheck='checked', core_query='interpreted'):
    """Return the staged reply only after the existing provider/source checks."""
    observation.provider.require_current(lake=lake, mode=recheck, engine=core_query)
    if not observation.graph.unchanged():
        raise edit.EditError('E_STALE', 'Surface source changed during inspection')
    return encode(observation.reply)


def apply(path, entry, expected, body, provider, *, lake=None, recheck='checked', core_query='interpreted'):
    _check_options(recheck, core_query)
    replacement = edit.BodyReplacement.parse(body, experimental_failure_scopes=True)
    with edit.edit_lock():
        source = edit.BodySource(path)
        span = selected_span(source.root, entry)
        captured = provider_snapshot.capture(provider, lake=lake, engine=core_query)
        if bound_revision(source.graph, source.root, captured) != expected:
            raise edit.EditError('E_STALE', 'Surface or Core source changed; inspect again')
        proposed = source.propose(replacement, span)
        checked = proposed.selection(entry, captured)
        next_revision = bound_revision(proposed, proposed.root, captured)

        def recheck_provider():
            captured.require_current(lake=lake, mode=recheck, engine=core_query)

        durability = source.publish(proposed, recheck_provider=recheck_provider)
        metadata = boundary(captured)
        metadata['profile'] = checked['profile']
        return dict(status='applied', revision=next_revision, validation='surface-check-passed',
                    **metadata, **durability)
