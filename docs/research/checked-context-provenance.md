# Checked context and compiler identity

This is a proposed tooling boundary, not an implemented public response or a
compiler-correctness proof. The [selected-entry collector](../../surface/tests/context/custody/README.md)
is internally qualified at `a806eb032`; its public context, basis and edit gates
remain open in #307. Existing
Source-only context revisions and provider-bound edit revisions keep their
meanings; neither silently becomes a compiler or runtime certificate.

A useful fact has to identify the whole checked source graph, exact authored
selection, resolved provider closure and full interface, actual loaded compiler,
query artifact, admission profile and limits. Public API identity alone cannot
bind changed bodies or equal-byte import retargeting. A checked provider snapshot
is still not admission of the generated client, physical provider identity or
proof that the authored behavior matches a task.

## Two explicit execution profiles

| Candidate | Actual executable inputs | Main tradeoff |
| --- | --- | --- |
| Development checkout | Verified compiler/tool source, controlled fresh source loading, Core build-source inventory and a sealed actual declaration artifact | Reflects current qualified source but requires more dependency capture and final revalidation. |
| Installed captured tool | Captured compiler bundle loaded from those exact bytes, sealed query artifact, explicit configuration and reviewed build-source manifest | Can reuse a small immutable installation; edits in an unrelated checkout deliberately do not change the compiler being executed. |

The installed model is the more promising later distribution path. A reply
would name the genuinely installed compiler. It must never imply that a changed
checkout was executed. Building/reselecting a new installation changes its basis.
Report direct inputs separately from historical build-source provenance; do not
advertise hundreds of source dependencies as one merely by hiding their names
inside a manifest. The current conservative checkout inventory motivates a
1,024-file ceiling; a captured profile may fit 256 direct files. These are
availability candidates, not measured costs or selected defaults.

A bundle is not just a ZIP of the current Python files. Existing ROOT, import,
Core script/executable/lock and working-directory assumptions need explicit
adapters. A controlled worker must load captured source without bytecode-cache
or alternate-package fallback. Python's `-B` suppresses bytecode writes; it is
not a source-execution seal. Hash-cache validation also leaves timestamp-cache
semantics unchanged. [Python command-line reference](https://docs.python.org/3.12/using/cmdline.html)
A reviewed source loader can compile captured bytes directly; the loader and
trusted interpreter remain part of the boundary. [Python import loaders](https://docs.python.org/3/library/importlib.html#importlib.abc.InspectLoader.source_to_code)

## Query provenance and bounded work

The executed declaration binary needs a versioned seal binding its actual bytes
to a successful reviewed build/source inventory and toolchain. This is a trusted
build-correspondence assertion, not a hash-based proof of source equivalence.
An old receipt containing only size/inode/mtime cannot acquire that guarantee
retroactively. Revalidate the full returned interface as well as provider paths
and bytes; unchanged signatures or closure revisions alone are insufficient.

The first candidate can select the compiled query only, leaving legacy query
routes unchanged. It need not hash a two-gigabyte Lake cache: bind the actual
query artifact and the deliberately selected source/configuration inventory.
Artifact capture and execution must use the same qualified immutable snapshot
or locking protocol. Read-only permissions and stat tuples alone do not provide
that protocol. Foreign implementations, the OS and Python runtime are named
trust boundaries rather than silently included in the source seal.

Capture, check and collect one entry; build the complete reply; revalidate source,
provider/interface, compiler/query and profile before publication. Bound input
bytes, node visits, dependencies, time and complete UTF-8 output. On exhaustion
or ambiguity return no facts or usable basis. Keep presentation separate from
the facts basis; source-format fallback cannot discard an explicit request.

## Gates before an opt-in context tool

The [captured compiler qualification packet](../../surface/tests/context/captured-compiler/README.md)
freezes the first internal loading contract and proposed checker inventory.
Literal loader probes, actual Source-only checker parity and real compiled-query
qualification are separate gates; the packet selects no public response or basis.

The [bounded captured Source bridge](results/surface-custody-context/captured-bridge-summary.json)
now qualifies the 38-member installation with actual provider queries, complete
normal Source checking, exact internal facts and final suppression under the
retained finite faults. Full independent descriptor comparison, actual framing
overflow and standard-restored replay pass in both Python modes. The
[separate combined follow-up](results/surface-custody-context/combined-controls-summary.json)
adds actual final Core65, late walk-budget exhaustion, closed-session refusal,
installed-A/changed-checkout-B isolation and consumer approval controls. Its
downloaded receipt-reader audit is offline, with no relocated worker execution.
B06 and unqualified broader permutations retain their limits. This installation
has no public facts basis or edit authority.

The [separately approved refresh](results/surface-custody-context/installed-refresh-summary.json)
now captures the Source regular-descriptor fix and R3 admission changes while
preserving the old installation. Its primary, actual FIFO, valid stale-pyc,
member/policy/loader and complete-reply framing gates pass in both Python modes.
Independent offline readers, eighteen corrupted-copy controls per mode and
verified private-release restore also pass. These remain finite internal-tool
checks; regular-file IO/name resolution still have no hard global deadline.
Authored explicit-instance facts and B06 remain unavailable.

The [lossless presentation study](results/surface-custody-context/custody-format-summary.json)
saves only about 6.1–6.3% on complete historical debug replies. Next freeze fair
opt-in fact/dependency delivery with inspectable complete receipts and actual
independently expected edits. Charge schemas, teaching, retrieval, verification,
failures and repairs before choosing a public default or claiming agent savings.

Freeze the chosen profile and exact dependency inventory first. Test stale helper
and provider bodies, equal-byte retargets, query replacement, compiler loading,
profile changes and final-check races. For installed mode, add separate cases
showing that unrelated checkout edits leave the named old tool unchanged; do not
rewrite the original checkout-oriented oracle to claim the same dependency set.
Preserve ordinary default replies and existing edit revisions. A facts token may
become an edit precondition only after complete rechecking and real
Surface→Core→Reference/native edit tests with independent behavior expectations.

Measure reduced retrieval and repair against complete full-source and equally
focused Core controls. Charge packaging/teaching, all replies, failed captures,
repairs and query work. Neither a smaller source example nor this architecture
establishes a whole-agent gain. The minimum 2× goal remains open.
