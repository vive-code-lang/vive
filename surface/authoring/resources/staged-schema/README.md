# Staged schema writes

**Unqualified maintenance candidate.** These are the jointly reviewed R2 source
sketches. Source admission, grader registration, runtime observations, token
counts and model trials remain open.

DefraDB writes the SDL into a staged collection directory. Its writer requires
a full write, then a successful stream flush, file sync and consuming close.
The caller continues with the store and directory only after that success.
The [original writer](https://github.com/vive-code-lang/vive/blob/32181c15a891d96d9e48234e6ee7ab9508331b46/ports/defradb/natural_rest_server/registry.c)
supplies the independent policy. The later [reopen fixture](https://github.com/vive-code-lang/vive/blob/52ddc612c54403f9d7eab53b29a0c2037f6c1ee7/ports/defradb/natural_rest_server/registry_group_reopen.py)
supplies real SDLs of 28 bytes for Flags and 36 for Users.

The proposed buffered seed accepts an in-range write count and immediately
closes the stream. The maintenance edit compares the raw count with the
requested length, flushes and then syncs the same open file, and returns success
only after close succeeds. The two SDLs exercise the same edit.

## Source controls

- The [Surface client](persist.surface.vive) uses one owner and one immediate
  scalar pattern. Its count domain covers 0 through 63.
- The [handwritten Core client](persist.core.vive) shares one ordinary close
  block and one tagged return. A malformed count or unit payload while the
  owner is live follows trap cleanup. A malformed close result traps after
  consumption. Ordinary refusal is Err(0).
- The common [declaring provider](provider.vive) exposes acquisition, write,
  flush, sync and consuming close separately. Its owner wrappers follow the
  [reviewed Reader control](../../../tests/context/scoped-recovery/core-controls/provider.vive).
- The [POSIX adapter](adapter.c) binds the path and SDL for one request. The
  harness passes the same byte length to the client. A successful fdopen
  transfers the raw descriptor into the stream. A failed fdopen closes the raw
  descriptor inside acquisition.

The adapter forwards every fwrite count. For W06, Count(0) on a nonempty
request causes one close and Err(0). A zero-length request with Count(0)
continues through flush, sync and close. The earlier write-level Err/ferror
interpretation belongs to R1. In R2 a rejected write tag is a separate
typed-provider control.

## Independent grading proposal

| Cohort | What to observe |
| --- | --- |
| 14 proposed helper histories | Public result, exact primitive order and count, and the identity of the stream. A positive short count skips explicit flush and sync. A failed flush skips sync. Close consumes on either exit. A successful write leaves the exact SDL at the staged path. |
| 3 proposed typed-boundary controls | Keep invalid provider payloads and the language trap distinct from ordinary I/O refusal. Observe whether a live owner still requires cleanup or close already consumed it. |
| 7 proposed caller contexts | Keep staging, rename, root-directory sync and in-memory insertion outside the helper score. After a rename and failed root sync, the original caller preserves publication without insertion. The [later caller](https://github.com/vive-code-lang/vive/blob/52ddc612c54403f9d7eab53b29a0c2037f6c1ee7/ports/defradb/natural_rest_server/registry.c) still attempts insertion. |

Final bytes can agree even when sync precedes flush. A failed write can leave a
prefix, and libc may flush internally during fclose. Observe explicit adapter
calls and avoid prescribing the bytes left by a failed write.

Both agent conditions need equivalent symbol lookup and full-source access.
Account for the selected client, declaring provider, POSIX adapter, request
setup, SDL, instructions, retrieval, tool output, failed edits, repairs and
verification. Hold the production implementation back from both editing agents.
Freeze complete before editions and tool/grader inputs before measurement.
With shared tokens P and respective client tokens S and C, a twofold complete
source saving requires C >= 2*S + P. Preserve the [negative E05 study](../maintenance/results/STUDY-01.md)
and [contraction A](../../../tests/context/scoped-recovery/contraction/README.md),
which used 508/512 Surface tokens versus 842/843 factored Core tokens including
its provider.
