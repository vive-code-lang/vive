"""Unrun captured scoped-origin worker draft; no public or edit authority.

Root must separately approve the complete known 43-member mapping before bundle
encoding/launch. This worker cannot approve its own or its policy's source hash.
The unchanged historical bootstrap enforces the complete 16 KiB outer frame.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import sys

# Refuse before any surface.* import can fall through to a mutable checkout.
_LOADER = globals().get('__loader__')
if not isinstance(getattr(_LOADER, 'identity', None), str):
    raise RuntimeError('captured-loader-required')

from surface.tools import profile_data as policy
from surface.tools import checked_snapshot, sealed_query
from surface.compiler import modules as source_modules
from surface.compiler.authored_sites import AuthoredIndexError, index_scope_origins
from surface.compiler.core_calls import CoreLibrary
from surface.compiler.custody_facts import CustodyUnavailable, collect_entry
from surface.compiler.model import Diagnostic, Token
from surface.compiler.profiles import DEFAULT_SOURCE_PROFILE

_USED = False


class BridgeUnavailable(ValueError):
    def __init__(self, reason):
        self.reason = reason
        super().__init__(reason)


def _require(value, reason):
    if not value:
        raise BridgeUnavailable(reason)


def _blob(raw):
    return hashlib.sha1(b'blob ' + str(len(raw)).encode('ascii') + b'\0' + raw).hexdigest()


def _canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'),
                      ensure_ascii=False, allow_nan=False).encode('utf-8')


def _integer_json(value):
    # Request wire JSON has no cycles; canonicalization also rejects direct-call
    # cycles/nonfinite values. Reject Python-only subclasses and all floats.
    _canonical(value)
    pending = [value]
    while pending:
        item = pending.pop()
        if type(item) is dict:
            _require(all(type(key) is str for key in item), 'request-schema')
            pending.extend(item.values())
        elif type(item) is list:
            pending.extend(item)
        else:
            _require(item is None or type(item) in (str, int, bool), 'integer-JSON-profile')


def _installation():
    _require(__name__ == policy.WORKER and re.fullmatch(r'[0-9a-f]{40}', _LOADER.identity), 'captured-profile')
    expected = {**policy.COMPILER_OBJECTS, **policy.QUERY_OBJECTS}
    names = set(expected) | {policy.WORKER, policy.POLICY}
    _require(len(policy.COMPILER_OBJECTS) == 39 and len(names) == policy.CAPTURE_MEMBERS == 43
             and set(_LOADER.members) == names and set(_LOADER.sources) == names
             and tuple(_LOADER.namespaces) == policy.NAMESPACES, 'captured-members')
    total = 0
    for name in sorted(names):
        row = _LOADER.members[name]; raw = _LOADER.sources[name]
        package = name == 'surface.compiler'
        path = name.replace('.', '/') + ('/__init__.py' if package else '.py')
        _require(type(raw) is bytes and row['path'] == path and row['package'] is package
                 and row['blob'] == _blob(raw), 'captured-member-object')
        if name in expected:
            _require(row['blob'] == expected[name], 'captured-member-approval')
        total += len(raw)
    _require(len(names) <= policy.CAPTURE_MAX_MEMBERS and total <= policy.CAPTURE_MAX_BYTES,
             'captured-budget')
    for name in _LOADER.executed:
        if name == 'surface' or name.startswith('surface.'):
            module = sys.modules.get(name)
            _require(module is not None and getattr(module, '__loader__', None) is _LOADER,
                     'captured-module-identity')
    _require(DEFAULT_SOURCE_PROFILE.value == policy.NORMAL_SOURCE_PROFILE, 'captured-source-profile')
    return dict(installation=_LOADER.identity, member_count=len(names), source_bytes=total,
                compiler_revision=policy.COMPILER_REVISION,
                objects=[[name, _LOADER.members[name]['blob']] for name in sorted(names)])


def _policy_state():
    # All policy data is literal and internal. Its own hash is deliberately not a
    # policy literal: the separately addressed external approval binds that hash.
    return _canonical({name: value for name, value in vars(policy).items() if name.isupper()})


def _loaded_modules():
    # Retain only this worker's already loaded module objects, never checked
    # Bindings or caller-supplied correspondence. Final equality uses identity.
    return {name: sys.modules.get(name) for name in _LOADER.executed}


def _require_loaded_current(previous):
    _require(set(_LOADER.executed) == set(previous)
             and all(sys.modules.get(name) is module for name, module in previous.items()),
             'captured-module-identity')


def _request(request):
    _integer_json(request)
    required = {'schema', 'source', 'provider', 'artifact', 'build_record', 'selection'}
    _require(type(request) is dict and required <= set(request) <= required | {'limits'}
             and request['schema'] == 'internal-captured-bridge-request/1', 'request-schema')
    for key in ('source', 'provider', 'artifact', 'build_record'):
        value = request[key]
        _require(type(value) is str and bool(value) and '\0' not in value
                 and Path(value).is_absolute(), 'request-path')
    selection = request['selection']
    _require(type(selection) is dict and set(selection) ==
             {'function', 'function_span', 'statement', 'head_span'}, 'selection-schema')
    for key in ('function', 'statement'):
        _require(type(selection[key]) is int and selection[key] >= 0, 'selection-schema')
    for key in ('function_span', 'head_span'):
        span = selection[key]
        _require(type(span) is list and len(span) == 4 and
                 all(type(part) is int and part >= 1 for part in span) and
                 span[0] == span[2] and span[1] < span[3], 'selection-schema')
    limits = request.get('limits', {})
    _require(type(limits) is dict and set(limits) <= set(policy.LIMITS), 'limit-schema')
    limits = {**policy.LIMITS, **limits}
    for name, ceiling in policy.LIMITS.items():
        _require(type(limits[name]) is int and (1 if name == 'query_seconds' else 0)
                 <= limits[name] <= ceiling, 'limit-schema')
    return json.loads(_canonical(selection)), limits


def _record(path):
    fd = os.open(path, os.O_RDONLY | os.O_CLOEXEC | os.O_NONBLOCK)
    with os.fdopen(fd, 'rb') as stream:
        _require(stat.S_ISREG(os.fstat(stream.fileno()).st_mode), 'build-record-kind')
        raw = stream.read(policy.MAX_RECORD_BYTES + 1)
    _require(len(raw) <= policy.MAX_RECORD_BYTES, 'build-record-budget')
    return raw


def _decode(query, requested, anchor, limits):
    envelope = query.snapshot(requested, cwd=anchor, stdout_limit=limits['query_stdout'],
                              stderr_limit=limits['query_stderr'], seconds=limits['query_seconds'])
    return checked_snapshot.decode_snapshot(requested, envelope,
        max_files=limits['provider_files'], max_bytes=limits['provider_bytes'])


def _descriptor(request, graph, checked, index, baseline, installation, selection, limits):
    # index_scope_origins has already checked the actual checking-parse label
    # against its completed ledger. Graph's standalone marker path uses this
    # canonical basename, not the absolute requested filename or an alias name.
    _require(graph.trace_authored_origins is True
             and graph.source_profile is DEFAULT_SOURCE_PROFILE
             and index.source_name == graph.entry.name, 'bridge-state-changed')
    interface = _canonical(baseline.interface)
    return dict(kind='internal-captured-scope-origins-dependencies/1', public_revision=False,
        capture=installation,
        source=dict(requested=request['source'], canonical_entry=str(graph.entry),
            files=[dict(logical=str(logical), canonical=str(actual), bytes=len(raw), blob=_blob(raw))
                   for logical, (actual, raw) in graph.files.items()]),
        provider=dict(requested=baseline.requested, canonical_entry=baseline.entry,
            files=[dict(canonical=name, bytes=len(text.encode('utf-8')), blob=_blob(text.encode('utf-8')))
                   for name, text in baseline.sources],
            interface_blob=_blob(interface), interface_bytes=len(interface)),
        query=dict(artifact_blob=policy.ARTIFACT_BLOB, artifact_bytes=policy.ARTIFACT_BYTES,
            build_record_blob=policy.RECORD_BLOB, historical_build=policy.BUILD_REVISION,
            historical_Core_tree=policy.BUILD_CORE_TREE, checked_queries=2,
            requested_artifact=request['artifact'], requested_build_record=request['build_record'],
            authority='captured profile literals; same sealed read-only FD for both queries'),
        selection=selection, source_profile=DEFAULT_SOURCE_PROFILE.value,
        source_graph_limits=dict(modules=source_modules.MAX_MODULES, bytes=source_modules.MAX_BYTES,
                                 depth=source_modules.MAX_DEPTH, per_file_bytes=65536),
        limits=limits, anchor=str(graph.entry.parent),
        origins=dict(kind='internal-scope-origins/1', trace_authored_origins=True,
                     parse_source_name=index.source_name,
                     checked_source_profile=checked.source_profile.value),
        trust='Separate trusted loader/bootstrap, Python/stdlib, kernel exec/seals, dynamic runtime and source filesystem; '
              'historical build assertion is not source equivalence; no public basis or runtime/native theorem')


def run(request):
    global _USED
    if _USED:
        return dict(status='unavailable', reason='reused-worker', core_admission='not-run')
    _USED = True
    try:
        installation = _installation()
        selection, limits = _request(request)
        request_bytes = _canonical(request)
        selection_bytes, limits_bytes = _canonical(selection), _canonical(limits)
        installation_bytes = _canonical(installation)
        policy_bytes = _policy_state()
        effective_source_policy = _canonical(dict(source_profile=DEFAULT_SOURCE_PROFILE.value,
            graph_limits=[source_modules.MAX_MODULES, source_modules.MAX_BYTES, source_modules.MAX_DEPTH]))
        requested_source = Path(request['source'])
        original_target = requested_source.resolve(strict=True)
        anchor = original_target.parent
        record = _record(request['build_record'])
        with sealed_query.SealedQuery.capture(request['artifact'],
                expected_blob=policy.ARTIFACT_BLOB, expected_bytes=policy.ARTIFACT_BYTES,
                build_record=record, expected_record_blob=policy.RECORD_BLOB) as query:
            baseline = _decode(query, request['provider'], anchor, limits)
            library = CoreLibrary.for_source(baseline.entry, baseline.interface, output_directory=anchor)
            _require(library.path == Path(baseline.entry), 'provider-changed')
            graph = source_modules.Graph(requested_source, source_profile=DEFAULT_SOURCE_PROFILE,
                                         trace_authored_origins=True)
            _require(graph.entry == original_target, 'source-changed')
            entry = graph.read(graph.entry, Token('', 1, 1, graph.entry.name))
            checked = graph.check(entry, library)
            # Normal Graph.check has completed all ordinary checking and custody,
            # including unused bodies, before the separate internal index runs.
            index = index_scope_origins(entry.text, checked, source_name=entry.path.name)
            site = index.select(selection['function'], selection['function_span'],
                                selection['statement'], selection['head_span'])
            facts = collect_entry(checked, index, site, max_bindings=limits['max_bindings'],
                                  max_walk_entries=limits['max_walk_entries'])
            dependencies = _descriptor(request, graph, checked, index, baseline, installation, selection, limits)
            result = dict(status='collected-internal-captured-bridge', facts=facts,
                          dependencies=dependencies, query_admission='checked-provider-observations',
                          core_admission='not-run', public_basis=False)
            result_bytes = _canonical(result)
            loaded_modules = _loaded_modules()
            # Trusted N07-import-retarget intervention; fixed manual roots, never request-selected mutation paths.
            _require(type(sys.flags.optimize) is int and sys.flags.optimize in (0, 1), 'late-n07-prerequisite')
            _late_root = Path(('/tmp/vive-origin-n07-import-retarget-20261107-m0', '/tmp/vive-origin-n07-import-retarget-20261107-m1')[sys.flags.optimize])
            _require(request == dict(schema='internal-captured-bridge-request/1',
                     source=str(_late_root / 'pair/source.vive'), provider=str(_late_root / 'providers/reader.vive'),
                     artifact='/home/shahzad/~~/vive/docs/research/results/surface-custody-context/sealed-query/normal/inputs/declarations.elf',
                     build_record='/home/shahzad/~~/vive/docs/research/results/surface-custody-context/integration/core-integration-private-groups/query-build-record.json',
                     selection=dict(function=3, function_span=[11, 1, 11, 7], statement=2, head_span=[13, 34, 13, 40]))
                     and graph.entry == _late_root / 'pair/source.vive'
                     and len(entry.text.encode('utf-8')) == 773
                     and _blob(entry.text.encode('utf-8')) == '37b0feab81b919c1cc545c903c25c3dfe1d0cb08',
                     'late-n07-prerequisite')
            _late_provider_dir = _late_root / 'providers'
            _require(_late_root.resolve(strict=True) == _late_root
                     and _late_provider_dir.resolve(strict=True) == _late_provider_dir,
                     'late-n07-prerequisite')
            def _late_identity(info):
                return (info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns,
                        info.st_ctime_ns, info.st_mode)
            _late_root_fd = os.open(_late_root, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW | os.O_CLOEXEC)
            try:
                _late_root_stat = os.fstat(_late_root_fd)
                _require(stat.S_IMODE(_late_root_stat.st_mode) == 0o700
                         and _late_root_stat.st_uid == os.geteuid(), 'late-n07-prerequisite')
                _late_provider_fd = os.open('providers', os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW | os.O_CLOEXEC,
                                            dir_fd=_late_root_fd)
                try:
                    _late_dir_stat = os.fstat(_late_provider_fd)
                    _require(stat.S_IMODE(_late_dir_stat.st_mode) == 0o700
                             and _late_dir_stat.st_uid == os.geteuid(), 'late-n07-prerequisite')
                    _require(_late_identity(os.stat('providers', dir_fd=_late_root_fd, follow_symlinks=False)) ==
                             _late_identity(_late_dir_stat)
                             and set(os.listdir(_late_provider_fd)) == {'reader.vive', 'A.vive', 'B.vive', 'selected.vive'},
                             'late-n07-prerequisite')
                    _late_files = {}
                    for _late_name, _late_size, _late_blob in (
                            ('reader.vive', 21, '05bed08ecf077bedfd62f9c61e7acb10049138f7'),
                            ('A.vive', 1091, 'aa3cdb92e5f1d93ce57dcd991b9fdff7f07fb614'),
                            ('B.vive', 1091, 'aa3cdb92e5f1d93ce57dcd991b9fdff7f07fb614')):
                        _require((_late_provider_dir / _late_name).resolve(strict=True) ==
                                 _late_provider_dir / _late_name, 'late-n07-prerequisite')
                        _late_fd = os.open(_late_name, os.O_RDONLY | os.O_NONBLOCK | os.O_NOFOLLOW | os.O_CLOEXEC,
                                           dir_fd=_late_provider_fd)
                        try:
                            _late_before = os.fstat(_late_fd)
                            _require(stat.S_ISREG(_late_before.st_mode) and stat.S_IMODE(_late_before.st_mode) == 0o600
                                     and _late_before.st_uid == os.geteuid() and _late_before.st_nlink == 1
                                     and _late_before.st_size == _late_size, 'late-n07-prerequisite')
                            _late_bytes = os.read(_late_fd, _late_size + 1)
                            _require(len(_late_bytes) == _late_size and _blob(_late_bytes) == _late_blob
                                     and _late_identity(os.fstat(_late_fd)) == _late_identity(_late_before)
                                     and _late_identity(os.stat(_late_name, dir_fd=_late_provider_fd,
                                                               follow_symlinks=False)) == _late_identity(_late_before),
                                     'late-n07-prerequisite')
                            _late_files[_late_name] = _late_identity(_late_before)
                        finally:
                            os.close(_late_fd)
                    _require(_late_files['A.vive'][:2] != _late_files['B.vive'][:2], 'late-n07-prerequisite')
                    _late_alias = os.stat('selected.vive', dir_fd=_late_provider_fd, follow_symlinks=False)
                    _require(stat.S_ISLNK(_late_alias.st_mode) and stat.S_IMODE(_late_alias.st_mode) == 0o777
                             and _late_alias.st_uid == os.geteuid()
                             and os.readlink('selected.vive', dir_fd=_late_provider_fd) == 'A.vive',
                             'late-n07-prerequisite')
                    try:
                        os.stat('.selected-next.vive', dir_fd=_late_provider_fd, follow_symlinks=False)
                    except FileNotFoundError:
                        pass
                    else:
                        _require(False, 'late-n07-prerequisite')
                    os.symlink('B.vive', '.selected-next.vive', dir_fd=_late_provider_fd)
                    _late_new = os.stat('.selected-next.vive', dir_fd=_late_provider_fd, follow_symlinks=False)
                    _require(stat.S_ISLNK(_late_new.st_mode) and stat.S_IMODE(_late_new.st_mode) == 0o777
                             and _late_new.st_dev == _late_alias.st_dev and _late_new.st_ino != _late_alias.st_ino
                             and os.readlink('.selected-next.vive', dir_fd=_late_provider_fd) == 'B.vive'
                             and _late_identity(os.stat('selected.vive', dir_fd=_late_provider_fd,
                                                       follow_symlinks=False)) == _late_identity(_late_alias)
                             and os.readlink('selected.vive', dir_fd=_late_provider_fd) == 'A.vive',
                             'late-n07-transition')
                    os.replace('.selected-next.vive', 'selected.vive',
                               src_dir_fd=_late_provider_fd, dst_dir_fd=_late_provider_fd)
                    _late_after = os.stat('selected.vive', dir_fd=_late_provider_fd, follow_symlinks=False)
                    _require((_late_after.st_dev, _late_after.st_ino, _late_after.st_mode) ==
                             (_late_new.st_dev, _late_new.st_ino, _late_new.st_mode)
                             and os.readlink('selected.vive', dir_fd=_late_provider_fd) == 'B.vive',
                             'late-n07-transition')
                    try:
                        os.stat('.selected-next.vive', dir_fd=_late_provider_fd, follow_symlinks=False)
                    except FileNotFoundError:
                        pass
                    else:
                        _require(False, 'late-n07-transition')
                    _late_dir_after = os.stat('providers', dir_fd=_late_root_fd, follow_symlinks=False)
                    _require((_late_dir_after.st_dev, _late_dir_after.st_ino, _late_dir_after.st_mode) ==
                             (_late_dir_stat.st_dev, _late_dir_stat.st_ino, _late_dir_stat.st_mode)
                             and set(os.listdir(_late_provider_fd)) == {'reader.vive', 'A.vive', 'B.vive', 'selected.vive'},
                             'late-n07-transition')
                    for _late_name, _late_stamp in _late_files.items():
                        _require(_late_identity(os.stat(_late_name, dir_fd=_late_provider_fd,
                                                       follow_symlinks=False)) == _late_stamp,
                                 'late-n07-transition')
                finally:
                    os.close(_late_provider_fd)
            finally:
                os.close(_late_root_fd)
            # A byte-only check cannot see an equal-byte import retarget.
            current = _decode(query, request['provider'], anchor, limits)
            baseline.require_same(current)
            index.require_current(checked)
            _require_loaded_current(loaded_modules)
            _require(_canonical(request) == request_bytes
                     and _canonical(selection) == selection_bytes
                     and _canonical(limits) == limits_bytes
                     and _canonical(_installation()) == installation_bytes
                     and _policy_state() == policy_bytes
                     and _canonical(dict(source_profile=DEFAULT_SOURCE_PROFILE.value,
                         graph_limits=[source_modules.MAX_MODULES, source_modules.MAX_BYTES, source_modules.MAX_DEPTH]))
                         == effective_source_policy
                     and _canonical(result) == result_bytes, 'bridge-state-changed')
            _require(_canonical(_descriptor(request,graph,checked,index,baseline,installation,selection,limits))
                     == _canonical(dependencies), 'bridge-state-changed')
            _require(graph.unchanged() and requested_source.resolve(strict=True) == original_target,
                     'source-changed')
        return result
    except Diagnostic as error:
        return dict(status='source-rejected', diagnostic=error.record(), core_admission='not-run')
    except sealed_query.ProviderRejected:
        return dict(status='provider-rejected', reason='provider-rejected', core_admission='not-run')
    except (BridgeUnavailable, AuthoredIndexError, CustodyUnavailable,
            checked_snapshot.SnapshotUnavailable, sealed_query.QueryUnavailable) as error:
        return dict(status='unavailable', reason=error.reason, core_admission='not-run')
    except (OSError, ValueError, RuntimeError, TypeError, RecursionError):
        return dict(status='unavailable', reason='bridge-input-or-filesystem', core_admission='not-run')
