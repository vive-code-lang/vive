"""Bind expected worker metadata to an already-owned ordinary inspection.

Object observation uses the existing Git revision primitive on owned bytes.
Expectation construction is pure and receives no worker output. Producer data
remains independently selected; neither stage grants producer or freshness
authority.
"""
from dataclasses import dataclass
import json
from pathlib import Path
import re

from surface.compiler import modules
from surface.tools import edit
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


def _git_object(value):
    _need(type(value) is str and re.fullmatch(r'[0-9a-f]{40}', value) is not None, 'git-object')
    return value


@dataclass(frozen=True)
class DependencyObjects:
    source: tuple
    provider: tuple
    interface: tuple


def observe_objects(inspection):
    """Ask Git about captured bodies, without reopening any source pathname.

    Snapshot all rows before the first Git call. IDs and their exact input bytes
    stay together; the pure join subsequently checks that association. Git and
    its configured execution environment remain trusted, as in edit.revision.
    """
    _need(inspection.reply.get('validation') == 'surface-check-passed', 'source-check')
    source = tuple((str(logical), str(actual), raw)
                   for logical, (actual, raw) in inspection.graph.files.items())
    provider = tuple((name, text.encode('utf-8')) for name, text in inspection.provider.sources)
    interface = _canonical(inspection.provider.interface)
    _need(all(type(row[2]) is bytes for row in source), 'source-identities')
    return DependencyObjects(
        tuple((*row, _git_object(edit.revision(row[2]))) for row in source),
        tuple((*row, _git_object(edit.revision(row[1]))) for row in provider),
        (interface, _git_object(edit.revision(interface))))


@dataclass(frozen=True)
class DependencyExpectation:
    _bytes: bytes

    @property
    def value(self):
        """Expose a new complete value without a mutable expected baseline."""
        return json.loads(self._bytes)


def expected_dependencies(inspection, request, *, producer, objects):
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
    _need(request['source'] == str(graph.requested_entry), 'source-request')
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
    _need(type(objects) is DependencyObjects, 'source-identities')
    current_source = tuple((str(logical), str(actual), raw)
                           for logical, (actual, raw) in graph.files.items())
    _need(type(objects.source) is tuple and len(objects.source) == len(current_source),
          'source-identities')
    files = []
    for expected, row in zip(current_source, objects.source):
        _need(type(row) is tuple and len(row) == 4
              and type(row[0]) is str and type(row[1]) is str and type(row[2]) is bytes
              and row[:3] == expected, 'source-identities')
        logical, actual, raw, identity = row
        _need(type(raw) is bytes, 'source-bytes')
        files.append(dict(logical=logical, canonical=actual,
                          bytes=len(raw), blob=_git_object(identity)))
    current_provider = tuple((name, text.encode('utf-8')) for name, text in provider.sources)
    _need(type(objects.provider) is tuple and len(objects.provider) == len(current_provider),
          'provider-identities')
    provider_files = []
    for expected, row in zip(current_provider, objects.provider):
        _need(type(row) is tuple and len(row) == 3 and type(row[0]) is str
              and type(row[1]) is bytes and row[:2] == expected, 'provider-identities')
        name, raw, identity = row
        provider_files.append(dict(canonical=name, bytes=len(raw), blob=_git_object(identity)))
    interface = _canonical(provider.interface)
    _need(type(objects.interface) is tuple and len(objects.interface) == 2
          and type(objects.interface[0]) is bytes and objects.interface[0] == interface,
          'interface-identities')
    value = dict(kind='internal-captured-scope-origins-dependencies/1', public_revision=False,
        capture=selected['capture'],
        source=dict(requested=request['source'], canonical_entry=str(graph.entry), files=files),
        provider=dict(requested=str(provider.requested), canonical_entry=provider.entry,
            files=provider_files, interface_blob=_git_object(objects.interface[1]),
            interface_bytes=len(interface)),
        query=query, selection=selection, source_profile=graph.source_profile.value,
        source_graph_limits=dict(modules=modules.MAX_MODULES, bytes=modules.MAX_BYTES,
                                 depth=modules.MAX_DEPTH, per_file_bytes=65536),
        limits=selected['limits'], anchor=str(graph.entry.parent),
        origins=dict(kind='internal-scope-origins/1', trace_authored_origins=True,
                     parse_source_name=root.path.name,
                     checked_source_profile=inspection.checked_source_profile),
        trust=selected['trust'])
    return DependencyExpectation(_canonical(value))
