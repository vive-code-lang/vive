# Staged schema writing as an agent maintenance task

This is a source-reviewed candidate, not a registered study or implementation
result. It tests whether checked resource operations help agents repair useful
code with fewer complete task tokens. It does not select a runtime, syntax,
durability theorem or database parity claim.

The production oracle is `write_schema` in
[`registry.c` at 32181c15a](https://github.com/vive-code-lang/vive/blob/32181c15a891d96d9e48234e6ee7ab9508331b46/ports/defradb/natural_rest_server/registry.c#L114).
The helper is unchanged at
[`52ddc612c`](https://github.com/vive-code-lang/vive/blob/52ddc612c54403f9d7eab53b29a0c2037f6c1ee7/ports/defradb/natural_rest_server/registry.c#L143),
but its caller changed. Root and an independent agent reviewed these sources;
Jeff supplied factored Surface/Core sketches afterward. Those sketches are
candidate answers, never the expected-behavior oracle.

## The obligation is more than closing a file

The helper exclusively creates a file, then transfers its raw descriptor to a
buffered stream. If transfer fails, it attempts one raw close. Once transfer
succeeds, that stream is the sole closing owner; the descriptor used by `fsync`
is a non-owning identity for the same underlying file.

Success requires the full byte count, then explicit flush, then descriptor sync,
then one successful consuming stream close. A short write skips flush and sync;
flush refusal skips sync. Every acquired stream is still closed exactly once.
Close refusal consumes the stream and cannot justify retrying or reusing it.
Rewriting `close_success && prior_success` as `prior_success && close_success`
would leak after an earlier failure.

These distinctions motivate the general resource plan: ownership, operation
order, partial progress, consuming failure and publication are separate facts.
They apply beyond SSH and beyond files. A source-level cleanup abbreviation
must retain each operation's actual behavior and outcome.

No exact failed-write disk prefix follows from a short count. Stream close can
flush internally even when the client correctly skips explicit flush. Physical
adapter tests must observe real consumption, not merely return a scripted error.

## Keep the publication boundary and source versions straight

The editable helper ends before store creation, directory sync and rename. The
historical caller preserves a published directory if the subsequent root sync
fails, returns failure and does not insert the entry in memory. The later caller
also preserves publication but attempts insertion despite the sync failure.
Neither version rolls rename back. A helper-only score must not silently choose
between those caller policies.

The later
[`registry_group_reopen.py`](https://github.com/vive-code-lang/vive/blob/52ddc612c54403f9d7eab53b29a0c2037f6c1ee7/ports/defradb/natural_rest_server/registry_group_reopen.py)
supplies real 28-byte Flags and 36-byte Users schemas. It exercises successful
reopening and duplicate physical ownership, not injected writer failure paths;
it did not exist at the introducing revision.

## Candidate histories and a fair control

Before selecting executable adapters, freeze these independent groups:

| Group | Proposed coverage |
| --- | --- |
| Ordinary helper | 14 histories: two complete successes, exclusive-create refusal, transfer refusal with either raw-close outcome, positive short/zero writes, flush/sync/consuming-close refusals, and combined prior/close failures |
| Typed boundary | Three separate malformed Count/Done/close outcomes; distinguish admission failures from ordinary I/O errors |
| Caller context | Seven unscored helper contexts covering later store/sync/rename/root-sync and cleanup behavior at its exact source version |

Use a compact handwritten Core control sharing one close path and a tagged
result. Give both agents equivalent symbol retrieval and full-source access.
The common provider may perform mechanical acquisition/transfer, but write,
flush, sync and close remain separate observable primitives. It must not hide
the expected-count comparison, ordering policy or result decision.

Bind the expected count to the installed input bytes for both candidates. The
first adapter mapped zero-with-error differently from C's `count == N` for a
hypothetical zero-byte input. Independent review prompted a source-only revision:
the adapter now forwards every raw count and never calls `ferror`. Zero of zero
therefore reaches flush/sync/close; zero of 28 closes and refuses. A rejected
write tag belongs to separate typed-provider controls. The original proposal's
write-level-error interpretation is historical; freeze revised histories before
execution. This source correction is not runtime qualification or admission of
empty SDL as a database business input.

Charge the provider, adapters, requests, source retrieval, context, failed
attempts, repairs and verification. With shared source cost P, Surface source S
and Core source C, the provider-inclusive 2× screen requires `C >= 2*S + P`.
A tiny useful routine may miss it even with a much shorter Surface body.
Preserve that negative result; larger clients and lossless selective context
are separate candidates, never excuses to hide required setup.

## Placement in the implementation plan

Surface S2/S3 first completes selected custody inspection and independent
actual-body edits; S5 supplies separately qualified adapters and behavior
histories. Core retains its existing ownership/result rules and factored client
as the control. Jointly register the grader, source/tool pins, held-back oracle,
cost accounting and mutation controls before any model or timed run. Keep prior
E05 and other failed minimum-2× screens unchanged. This proposal introduces no
language or ABI change; both maintained specs remain compatible.
