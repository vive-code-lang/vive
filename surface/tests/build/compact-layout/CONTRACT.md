# Optional compact ELF layout: preimplementation qualification plan

Plan-only role Shahzad/CompactLayoutCases; Root owns selection, implementation,
Git freeze and execution. No Source/compiler edit, build, target run, HEAD/index
change or publication occurred while authoring these four files. All numerical
expectations are literal reuse; Root reviewed and approved PLAN.json before implementation.

## Selected option and failure policy

Propose `build-lib --link-layout compact`, applying the same controlled recipe to
single and grouped bundles. Its two transformation flags are
`-Wl,--strip-all` and `-Wl,-z,noseparate-code`. Preserve default invocation flags
and default manifest shape when the option is omitted. Keep `--opt` independent;
no LTO, ICF, rosegment alternative, Source/Core rewrite or new arbitrary flags.

Compact must not silently accept an ignored linker option. A warning can still
have process exit0, so propose compact-only `-Wl,--fatal-warnings` as diagnostic
enforcement, recorded separately from transformation policy. Root approved
this strictness before the preimplementation freeze. A linker that rejects these flags, rejects strict
diagnostics, or cannot establish the promised mode is unsupported. Preserve its
actual exit/stderr and publish no completed manifest; never fall back to default.
Freshness, existing-destination and all existing normal Source/native entry gates
remain authoritative. No provider/host/view/owner authority is added.

## Exact bounded workload

SOURCES.json identifies the four already-qualified #421 Source graphs and their
Git objects; CASES.json copies six exact success oracles and one separate false
oracle. Run the eight existing O2 logical bundles per arm: record pair group,
Result snapshot single, Outcome input single and helper/control count group,
each under auto/shared. Default omits the option; treatment adds compact.

Six rows x two call modes x two arms give24 success observations. One separate
#418 invalid-Bool oracle is associated with #421's shallow Mixed entry: Bool word2
must fail before its body, preserving the existing generated value-root false
payload of three zeros. It runs only in the record group, under both modes/arms:
four additional false observations. Total16 bundles/28 native value calls, zero
new independent numerical histories. Root reviews that explicit cross-Source
route association; equal leaf contracts do not equate nominal record types.
No pointer, O0/Os, old word-sum benchmark or full historical replay is planned.

## Required evidence and claim boundary

Use one fixed post-423 producing revision/toolchain. For each paired logical
bundle guard identical generated Core/C, runtime/public headers, APIs/fingerprints,
call_selection and ordinary compilation/link flags. Record actual compiler and
linker identities/versions, complete executed argv and process exits/raw outputs;
do not relabel reconstructed templates as observed linker execution. Preserve
exact Source/oracle/tool/import identities and UNKNOWN prebuilt-Core provenance.
No automatic Core build or payload-cache bundle. An optional same-PIC-object
strip-only relink is diagnostic, not an additional public recipe or new history.

Measure actual library bytes and complete bundle bytes, including compact recipe
metadata, APIs, all headers and LICENSE/NOTICE. Also record allocated bytes,
text/rodata/ELF headers and the resolved loader/dependency/version/license closure,
distinguishing platform-provided from delivered files. Check exports and their
binding/type/visibility, undefined/versioned symbols, relocations/PLT/GOT/NEEDED,
and within-library function-identity equality partitions (not absolute ASLR
addresses). Generated-header consumers must load the intended arm and return
all literal words/statuses. Inspect program headers and actual mappings: no RWE
LOAD, no stack/RELRO weakening, and explicitly record that read-only data can be
executable under noseparate-code. Keep actual manifests and first failures.
Retire only owned inactive ELF after every synchronous consumer finishes.

Publish only bounded file/bundle observations on the qualified Linux ELF
compiler/linker. Paired load-time/useful-work/RSS/PSS/page-fault and complete
application/dependency deployment gates remain open; no universal deployment,
resident-memory, performance, default-optimality or whole-agent win follows.
The historical14,736->5,832 single-object probe, LTO O2/Os counterevidence and
#414's789 metadata-byte loss remain unchanged, not rerun or repackaged as results
of this proposal. This packet contains no new measurement.

## Source and compatibility review

Root approved the separate invalid-Bool oracle association to the shallow entry's
identical scalar leaf contract, without equating nominal record types. The paired
language rules, Core ABI and historical interface lock remain compatible: this
option changes ELF packaging only. Public CLI/manifest documentation and both
references must describe the option before shipping. GNU ld documents the flags
and diagnostic policy in its [official options reference](https://sourceware.org/binutils/docs/ld/Options.html).
