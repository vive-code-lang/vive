"""Owned checked-provider observations for a separate opt-in inspection route.

The caller supplies its approved, request-scoped SealedQuery and fixed cwd. This
adapter neither approves nor closes that session and has no Lake/source-only
fallback. Its two host observations are not worker-reported query counts or
public custody, Source/Core admission or native evidence.
"""
from dataclasses import dataclass, field
import json
from pathlib import Path

from surface.tools.checked_snapshot import SnapshotObservation, decode_snapshot
from surface.tools.edit import revision
from surface.tools.provider_snapshot import SourceClosure
from surface.tools.sealed_query import MAX_SECONDS, MAX_STDERR, MAX_STDOUT, SealedQuery


@dataclass(frozen=True)
class CustodyProvider:
    _closure: SourceClosure
    _observation: SnapshotObservation
    _query: SealedQuery = field(repr=False, compare=False)
    _cwd: Path = field(repr=False)
    _configuration: tuple = field(repr=False)

    @property
    def requested(self):
        return self._closure.requested

    @property
    def entry(self):
        return self._closure.entry

    @property
    def sources(self):
        return self._closure.sources

    @property
    def revision(self):
        """The unchanged complete provider-source-v1 revision, not a basis."""
        return self._closure.revision

    @property
    def interface(self):
        """A fresh complete interface suitable for the caller's CoreLibrary."""
        return self._observation.interface

    def check_bytes(self):
        """Check captured paths/texts; this alone does not refresh import edges."""
        self._observation.check_bytes()

    def require_current(self):
        """Use the same owned session/configuration for the second observation.

        Complete interface equality is mandatory even when source revisions are
        equal. Query/session/provider/transport errors propagate unchanged; a
        failed refresh never becomes a successful sources-only observation.
        """
        current = _capture(self.requested, self._query, self._cwd, self._configuration)
        self._observation.require_same(current._observation)
        return current


def _owned_closure(observation):
    """Use the existing source-v1 manifest over already-owned strict rows.

    Do not decode_sources here: its legacy file reread is unnecessary after
    strict decoding and can reopen a substituted FIFO with a blocking open.
    Freshness remains the strict observation's check_bytes/require_same duty.
    """
    manifest = json.dumps(dict(entry=observation.entry,
        sources=[list(row) for row in observation.sources]), ensure_ascii=False,
        sort_keys=True, separators=(',', ':')).encode('utf-8')
    return SourceClosure(Path(observation.requested), observation.entry,
        observation.sources, revision(b'vive-core-provider-source-v1\0' + manifest))


def _capture(requested, query, cwd, configuration):
    stdout_limit, stderr_limit, seconds = configuration
    envelope = query.snapshot(requested, cwd=cwd, stdout_limit=stdout_limit,
                              stderr_limit=stderr_limit, seconds=seconds)
    observation = decode_snapshot(requested, envelope)
    closure = _owned_closure(observation)
    return CustodyProvider(closure, observation, query, cwd, configuration)


def capture(source, *, query, cwd):
    """Capture one checked observation from the caller's already-owned session.

    SealedQuery owns the two-call bound and its fixed configuration. Existing
    transport limits are retained; no new execution or approval policy is chosen
    here. The caller remains responsible for session lifetime and source/tool
    approval before entering this route.
    """
    if type(query) is not SealedQuery:
        raise TypeError('custody provider requires an already-owned SealedQuery')
    requested = Path(source).absolute()
    fixed_cwd = Path(cwd).resolve(strict=True)
    if not fixed_cwd.is_dir():
        raise ValueError('custody provider cwd must be a directory')
    return _capture(requested, query, fixed_cwd, (MAX_STDOUT, MAX_STDERR, MAX_SECONDS))
