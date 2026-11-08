# Trusted tool selection and relocatable installations

Design review, 2026-11-08. This plan separates trusted tool selection, byte
provenance and fresh input admission. No installer, package, new producer policy
or public custody route has been implemented or qualified by this review.

A caller already trusts the invoked compiler, its installation, host runtime,
filesystem and toolchain. The useful boundary is that inspected Source/provider
files, a selector, project settings or a saved receipt cannot choose executable
code. A digest or self-consistent manifest identifies offered bytes; it cannot
approve its own producer. This is not a sandbox against a caller replacing the
compiler they chose to trust.

| Question | Evidence needed |
| --- | --- |
| Why run this code? | Tool-owned installation or a deliberately trusted build/install mechanism |
| Which bytes and paths ran? | Exact selected source/profile, artifact, owner record, runtime and observed locations |
| What was checked now? | Ordinary Source admission, complete provider interface, dependency association and final freshness checks |

A trusted installation proves neither historical binary/source equivalence nor
native correctness. A stored capsule supplies neither installation approval nor
fresh admission. Keep these meanings distinct in both layers and their tools.

## Existing mechanisms and limits

The [owned runner](../../surface/tools/custody_runner.py) has no fixed install
pathname: it owns five exact known images and passes the admitted bootstrap,
profile, bundle and request through fixed stdin. Those same bytes can be located
under another explicitly selected prefix. Other images are not thereby admitted.

The [current profile recipe](../../surface/tests/context/scope-origins/captured/parser95df/installation.py)
and its [policy data](../../surface/tests/context/scope-origins/captured/parser95df/profile_data.py)
are a single known source recipe. The captured worker pins the historical query
`720751` and owner record `94f`, with their original source/build claims. Moving
those exact bytes is different from replacing them with fresh build output.
Preserve original records; record new observed locations separately.

[SealedQuery.capture](../../surface/tools/sealed_query.py) accepts trusted caller
expectations, checks the selected artifact/record bytes and seals its executable
input. It does not authenticate the record's owner assertion or freshly review
its source. The bootstrap's complete runtime/header is likewise an observation:
expected conditions must be selected independently of the reply being admitted.
The qualified 37 loaded members describe the tested path, not every Source path.

## Selected development direction

Use a small tool-owned, versioned installation description, resolved relative to
the trusted Vive installation. Start with an explicit development installation
of known artifacts; platform packaging is the ordinary distribution endpoint.
A deliberate trusted source-build installer may later populate the same contract.
Routine user builds should not require a new human attestation for every binary.

| Population method | Scope and remaining work |
| --- | --- |
| Exact known recipe and artifacts | Small first relocation study; historical query and bounded profile remain explicit prerequisites |
| Trusted source build/install | Review a new fixed producer startup policy that can bind actual completed local outputs; current historical policy cannot accept arbitrary replacements |
| Platform package | Bind description and images with the selected tool distribution; qualify platform/runtime compatibility and update behavior |

The description needs feature/protocol version, source-map/bootstrap identities,
query artifact/record, supported platform/runtime and bounded relative locators.
It must not come from cwd, inspected project settings, a capsule, an offered
expected hash or PATH discovery. This reuses existing Git/profile/build-record
concepts; no new signature service or generic attestation framework is selected.

A trusted installer owns its build, waits for completion and publishes the
binding only after required checks. Identical rebuilt output is legitimate.
Failure preserves the previous install or leaves the feature unavailable.
No inspection-time implicit download, encoding, source fallback or Lake rebuild
is selected for this route; existing ordinary commands keep their behavior.

Fresh local query outputs need a **new fixed producer contract** separating
reviewed producer source identity from installer-owned query binding. Do not
extend the six-key Source request with executable choices or modify historical
`865b`/`091` in place. Normal invocations need exact installation/input checks,
not a globally clean repository requirement copied from qualification tooling.

## Independent gates before public exposure

1. Relocate a complete known installation, remove original paths and require the
   complete host/worker join at the new prefix, without rewriting old records or
   claiming equal inode identities.
2. After the new local-build policy is reviewed, accept a completed trusted
   build, including identical output; refuse partial publication or failed builds.
3. Refuse an absent install even when a plausible copy exists in project settings
   or cwd. Do not discover, download or build it implicitly.
4. Reject executable/runtime/profile choices offered by Source, selectors or
   capsules, even when their hashes and manifests are internally consistent.
5. Refuse mixed or changed members/query/record after selecting an installation;
   valid provider declarations cannot compensate for producer drift.
6. Refuse unsupported runtime/platform or changed worker headers; do not learn
   their expected values from the reply. Legacy non-opt-in commands stay intact.

These are prospective controls. Source/provider retarget, full interface equality,
query ownership, native behavior and cancellation remain separate obligations.
The [Surface plan](../../surface/PLAN.md) places this work beside bounded complete
evidence and retrieval, before the first compact public route. Both specifications
remain compatible: this research changes no grammar, ABI, admission, public
schema, writer `--expect` or runtime default. No performance, deployment-size or
whole-agent token gain follows from the design review.
