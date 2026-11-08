"""Bind expected worker metadata to an already-owned ordinary inspection.

This pure helper neither reads files nor receives worker output. Producer data
must be independently selected by its caller; constructing an expectation does
not approve that producer or establish current source/provider freshness.
"""
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path

from surface.compiler import modules
from surface.tools.custody_selection import SelectionError, parse_selection


class DependencyError(ValueError):
    def __init__(self, reason):
        self.reason = reason
        super().__init__(reason)


def _need(value, reason):
    if not value:
        raise DependencyError(reason)


def _canonical(value):
    try:
        raw = json.dumps(value, sort_keys=True, separators=(',', ':'),
                         ensure_ascii=False, allow_nan=False).encode('utf-8')
        pending = [value]
        while pending:
            item = pending.pop()
            if type(item) is dict:
                _need(all(type(key) is str for key in item), 'integer-json')
                pending.extend(item.values())
            elif type(item) is list:
                pending.extend(item)
            else:
                _need(item is None or type(item) in (str, int, bool), 'integer-json')
        return raw
    except (TypeError, ValueError, UnicodeError, RecursionError) as error:
        raise DependencyError('integer-json') from error


def _blob(raw):
    return hashlib.sha1(b'blob '+str(len(raw)).encode('ascii')+b'\0'+raw).hexdigest()


@dataclass(frozen=True)
class DependencyExpectation:
    _bytes: bytes

    @property
    def value(self):
        """Expose a new complete value without a mutable expected baseline."""
        return json.loads(self._bytes)


def expected_dependencies(inspection, request, *, producer):
    """Derive dynamic identities before receiving W, without an ownership walk.

    The caller still owes producer/host selection, complete frame admission and
    final checked provider and source refreshes. Query counts in the selected
    template describe what the worker must report, not independent telemetry.
    """
    _need(inspection.reply.get('validation') == 'surface-check-passed', 'source-check')
    graph, root, provider = inspection.graph, inspection.root, inspection.provider
    _need(type(inspection.checked_source_profile) is str
          and inspection.checked_source_profile in ('control', 'readonly-bytes'), 'checked-profile')
    _need(graph.trace_authored_origins is False, 'ordinary-source-graph')
    _need(type(request) is dict and set(request) ==
          {'schema', 'source', 'provider', 'artifact', 'build_record', 'selection'}
          and request['schema'] == 'internal-captured-bridge-request/1', 'request')
    for key in ('source', 'provider', 'artifact', 'build_record'):
        name = request[key]
        _need(type(name) is str and bool(name) and '\0' not in name
              and Path(name).is_absolute(), 'request')
    _need(request['source'] == inspection.requested_source, 'source-request')
    _need(request['provider'] == str(provider.requested), 'provider-request')
    try:
        selection = parse_selection(_canonical(request['selection'])).as_json()
    except (SelectionError, DependencyError) as error:
        raise DependencyError('request') from error
    _need(type(producer) is dict and set(producer) == {'capture', 'query', 'limits', 'trust'},
          'producer-selection')
    # Freeze all selected values before assembling any dynamic descriptors.
    selected = json.loads(_canonical(producer))
    query = selected['query']
    _need(type(query) is dict and set(query) ==
          {'artifact_blob', 'artifact_bytes', 'build_record_blob', 'historical_build',
           'historical_Core_tree', 'checked_queries', 'authority'}, 'query-selection')
    _need(type(query['checked_queries']) is int and query['checked_queries'] == 2,
          'query-observations')
    query.update(requested_artifact=request['artifact'],
                 requested_build_record=request['build_record'])
    _need(root.path == graph.entry and graph.entry in graph.files, 'source-root')
    _need(root.text.encode('utf-8') == graph.files[graph.entry][1], 'source-root-bytes')
    files = []
    for logical, (actual, raw) in graph.files.items():
        _need(type(raw) is bytes, 'source-bytes')
        files.append(dict(logical=str(logical), canonical=str(actual),
                          bytes=len(raw), blob=_blob(raw)))
    interface = _canonical(provider.interface)
    value = dict(kind='internal-captured-scope-origins-dependencies/1', public_revision=False,
        capture=selected['capture'],
        source=dict(requested=request['source'], canonical_entry=str(graph.entry), files=files),
        provider=dict(requested=str(provider.requested), canonical_entry=provider.entry,
            files=[dict(canonical=name, bytes=len(text.encode('utf-8')),
                        blob=_blob(text.encode('utf-8'))) for name, text in provider.sources],
            interface_blob=_blob(interface), interface_bytes=len(interface)),
        query=query, selection=selection, source_profile=graph.source_profile.value,
        source_graph_limits=dict(modules=modules.MAX_MODULES, bytes=modules.MAX_BYTES,
                                 depth=modules.MAX_DEPTH, per_file_bytes=65536),
        limits=selected['limits'], anchor=str(graph.entry.parent),
        origins=dict(kind='internal-scope-origins/1', trace_authored_origins=True,
                     parse_source_name=root.path.name,
                     checked_source_profile=inspection.checked_source_profile),
        trust=selected['trust'])
    return DependencyExpectation(_canonical(value))
