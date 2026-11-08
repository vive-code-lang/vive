# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Private inspection join; caller approval and freshness remain separate.

No public CLI, basis, writer precondition, alternate worker or provider fallback.
WorkerSelection is owned data, never evidence approving its own producer/runtime.
"""
from copy import deepcopy
from dataclasses import dataclass
import json
from pathlib import Path

from surface.tools import custody_dependencies, custody_observation, custody_provider
from surface.tools import custody_runner, custody_selection, edit, resource_edit
from surface.tools.sealed_query import SealedQuery


@dataclass(frozen=True)
class WorkerSelection:
    installation: str
    interpreter: str
    artifact: str
    build_record: str
    optimize: int
    header_json: bytes
    producer_json: bytes

    def __post_init__(self):
        for value in (self.installation, self.interpreter, self.artifact, self.build_record):
            if type(value) is not str or not value or '\0' in value or not Path(value).is_absolute():
                raise ValueError('selected worker paths must be absolute strings')
        if type(self.optimize) is not int or self.optimize not in (0, 1):
            raise ValueError('selected worker mode must be integer 0 or 1')
        header, producer = self.header, self.producer
        if (type(header) is not dict or set(header) !=
                {'status', 'installation', 'runtime', 'configured_members', 'loaded_members'}
                or type(producer) is not dict or set(producer) != {'capture', 'query', 'limits', 'trust'}):
            raise ValueError('complete caller-selected header/producer data required')

    @property
    def header(self):
        if type(self.header_json) is not bytes:
            raise ValueError('immutable header JSON required')
        return custody_observation._json(self.header_json)

    @property
    def producer(self):
        if type(self.producer_json) is not bytes:
            raise ValueError('immutable producer JSON required')
        return custody_observation._json(self.producer_json)


@dataclass(frozen=True)
class InspectionEvidence:
    """Owned historical data; direct construction grants no approval."""
    objects: custody_dependencies.DependencyObjects
    observation_json: bytes
    worker_stdout: bytes

    @property
    def observation(self):
        """Return a fresh complete value, never a mutable stored baseline."""
        return json.loads(self.observation_json)


@dataclass(frozen=True)
class JoinedInspection:
    legacyreply: dict
    facts: dict | None
    request: dict | None
    worker_result: object | None
    provider: custody_provider.CustodyProvider
    dependencies: custody_dependencies.DependencyExpectation | None
    evidence: InspectionEvidence | None = None


def _finish(inspection):
    # The sealed adapter has no legacy lake/mode/engine keyword arguments.
    inspection.provider.require_current()
    if not inspection.graph.unchanged():
        raise edit.EditError('E_STALE', 'Surface source changed during inspection')


def _selected_function(root, entry, selection):
    names = list(root.functions)  # Includes declarations, never just body functions.
    function = root.functions.get(entry)
    if (function is None or function.body is None or function.body_span is None
            or entry in root.parser.public or function.token.text != entry):
        raise ValueError('select a private authored root body')
    token = function.token
    span = [token.line, token.column, token.line, token.column+len(token.text)]
    if selection.function != names.index(entry) or list(selection.function_span) != span:
        raise ValueError('selector does not name the inspected root function')
    return dict(file=root.path.name, ordinal=selection.function, name_span=span, name=entry)


def inspect_owned(path, entry, provider_path, selection, *, query, worker_selection):
    """Join one ordinary inspection to a separately approved fixed worker.

    Caller owns ordinary host/compiler/Git and producer/runtime selection. No
    constructor here turns offered data into approval. Final checks bind this
    inspection only; existing --expect/apply semantics are untouched.
    """
    if type(selection) is not custody_selection.Selection:
        raise custody_selection.SelectionError('owned custody Selection required')
    selection = custody_selection.parse_selection(custody_dependencies._canonical(selection.as_json()))
    if type(worker_selection) is not WorkerSelection:
        raise ValueError('owned fixed worker-selection data required')
    graph, root, body = resource_edit._prepare_inspection(path, entry)
    producer = worker_selection.producer
    if type(query) is not SealedQuery:
        raise TypeError('caller-owned SealedQuery required')
    selected_query = producer.get('query')
    if (type(selected_query) is not dict or query.artifact_blob != selected_query.get('artifact_blob')
            or query.record_blob != selected_query.get('build_record_blob')):
        raise ValueError('parent query differs from selected producer query')
    captured = custody_provider.capture(provider_path, query=query, cwd=graph.entry.parent)
    inspection = resource_edit._check_inspection(graph, root, body, entry, captured, include_context=True)
    if inspection.reply['validation'] == 'surface-check-failed':
        _finish(inspection)
        return JoinedInspection(inspection.reply, None, None, None, captured, None)
    function = _selected_function(root, entry, selection)
    request = dict(schema='internal-captured-bridge-request/1', source=str(graph.requested_entry),
        provider=str(captured.requested), artifact=worker_selection.artifact,
        build_record=worker_selection.build_record, selection=selection.as_json())
    objects = custody_dependencies.observe_objects(inspection)
    dependencies = custody_dependencies.expected_dependencies(inspection, request,
        producer=producer, objects=objects)
    prepared = custody_runner.prepare_request(worker_selection.installation, deepcopy(request))
    result = custody_runner.run_worker(prepared, interpreter=worker_selection.interpreter,
        cwd=str(graph.entry.parent), optimize=worker_selection.optimize)
    try:
        facts = custody_observation.receive_observation(expected_header=worker_selection.header,
            expected_dependencies=dependencies.value, function=function, selection=selection.as_json(),
            source=root.text, body_offsets=body, returncode=result.returncode,
            stdout=result.stdout, stderr=result.stderr, max_bindings=producer['limits']['max_bindings'])
    except custody_observation.ObservationError as error:
        # No live failure loaded policy is approved. Preserve the original
        # protocol cause/raw data; do not reinterpret a worker refusal as E_STALE.
        error.worker_result = result
        error.worker_request = deepcopy(request)
        error.worker_stdin = prepared.stdin
        raise
    evidence = InspectionEvidence(objects, custody_dependencies._canonical(dict(
        legacyreply=inspection.reply, request=request, expected_header=worker_selection.header,
        producer=producer, function=function, body_offsets=list(body), offset_units='unicode-codepoints',
        source_profile=graph.source_profile.value, checked_source_profile=inspection.checked_source_profile)),
        result.stdout)
    _finish(inspection)
    return JoinedInspection(inspection.reply, facts, deepcopy(request), result, captured, dependencies, evidence)
