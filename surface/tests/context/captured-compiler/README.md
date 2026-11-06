# Captured compiler qualification

This packet freezes the next internal loading boundary for #307. It is not a
public context command, facts basis, edit precondition or installed distribution.
The existing Source-only and provider-bound revisions keep their meanings.

The independently reviewed
[compiler inventory](compiler-inventory.json) proposes 34 checker/facts members.
The number is source-derived, not an observed minimum. Loader, bootstrap,
adapter and query inputs are additional dependencies. Do not discover extra
members from the checkout when an import is missing.

## Loading contract

Use one fresh `python -I -S -B` process per request. Compile the captured byte
buffers directly, once per imported member, with one canonical module object.
Register it before execution so dataclasses and relative imports use the same
types. `-B` alone does not prevent cached bytecode reads.

Declare every namespace, package initializer and source member explicitly.
`surface` and `surface.tools` are namespaces in the proposed checker profile;
`surface.compiler` executes its captured initializer. A reviewed installation
profile names logical modules, canonical relative member paths, package kinds
and ordinary Git blob identities. Its bundle must contain exactly those bytes.
Reject duplicates, unknown initializers, missing parents, path escapes and
undeclared `surface.*` imports, even when suitable files exist on disk.

Give modules an installation origin, not a mutable checkout filename. Retain
the captured bytes through response construction. Reused Vive modules, prior
requests or an unexpected import finder must not enter a fresh worker. Record
the actual Python implementation, version and flags. Supported optimization
modes have different execution descriptors.

An old approved installation A continues to run A after a checkout changes or
disappears. It must not claim to have run the changed checkout B. Selecting a
new B installation requires explicit new approved member identities, even when
both produce the same facts. These mechanics are not a sandbox for malicious
Python, a proof of compiler correctness or a hermetic interpreter/OS seal.

The initial launcher remains an explicitly trusted file. Its identity and all
adapter files must be included in later execution provenance; verifying compiler
members alone does not authenticate the launcher that verifies them.

## Independent gates, in order

1. Freeze tiny literal probe sources and expected loading/refusal relationships.
   Include a stale pyc that actually fools a normal timestamp import, not only
   malformed bytecode. Qualify captured imports, canonical class identity,
   namespace/init refusal, old installation stability, late-import refusal,
   fresh-process rules and finite capture/reply limits.
2. Run the actual captured checker and collector against the previously frozen
   [custody oracle](../custody/README.md). Start with synthetic Reader metadata,
   explicitly labelled; no Core query, provider operation or native program runs.
   Preserve whole-program checking and normal refusal diagnostics.
3. Qualify a real compiled query and provider snapshot separately. Bind the
   executed artifact, trusted build seal, explicit cwd/environment/configuration,
   complete resolved source closure and full validated interface. Revalidate
   live inputs and interface at final publication. Mock JSON is not this gate.
4. Only then consider opt-in public facts and real revision-checked edits through
   Surface → Core → Reference/native with independent behavior expectations.

The candidate ceilings are 64 Python members, 2 MiB raw captured source, 256 KiB
per member and 16 KiB UTF-8 reply. Bound serialized inputs before decoding, too.
Budget exhaustion or any loading/checking failure returns no partial facts or
usable basis. Python/stdlib, trusted build correspondence, native query rendering
and OS execution remain named trust boundaries. Do not traverse the Lake cache
or hide historical build-source dependencies behind a single manifest count.

Both language specifications remain compatible: this first gate adds internal
test/loader machinery only; it changes no grammar, custody, ABI, Core admission,
public tool response or default. No spec edition or lock refresh is needed.
Token/latency and whole-agent gains, including the minimum 2× gate, remain open.

## Initial internal loader

`surface/tools/captured_loader.py` implements the first loading gate. Its profile
and byte bundle are separate inputs; profiles are trusted reviewed qualification
inputs, not approvals inferred from an untrusted bundle. The worker executes no
query or implicit build. Fifteen black-box component groups pass with normal and
optimized workers, including the unchanged independent four-member probes and
an exact 16 KiB complete response. The initial optimized-test pyc construction
failure and independently reproduced one-byte framing overflow are retained in
the qualification evidence; neither required changing the expected outcomes.

```sh
.venv/bin/python -m unittest surface.tests.component.test_captured_loader -v
.venv/bin/python -O -m unittest surface.tests.component.test_captured_loader -v
```

These are loader mechanics, not all proposed cases in [the case table](CASES.md).
The launcher, interpreter and standard library remain trusted. No dependency
bound covers arbitrary malicious Python execution.

## Actual checker, synthetic declaration input

The separate `test_captured_checker` gate captures the 34 declared compiler
members from published Git objects at `80f26bfb8`, plus one explicit fixture
adapter. It preserves the original eleven custody-entry literals, three semantic
refusals and marked-origin ambiguity. Collector budgets remain unavailable;
removing the required ownership member cannot fall back to the checkout. Five
groups pass with normal and optimized workers. This qualifies only that bounded
checker path, not every declared member's behavior or every Source profile.

`checker_probe.py` is captured as `surface.tools.captured_probe`; its served
logical path differs from its maintained test-source path. The adapter labels
the Reader interface as **synthetic test input**. No Core query, provider
operation, generated client admission, Reference or native application runs.
The first driver run ignored the oracle's `edit-input` role for the retained
formal; the corrected role-to-mode translation keeps the frozen oracle intact.
Query/build seals, complete final provider freshness, public basis and real
edited-client integration are still separate gates.

```sh
.venv/bin/python -m unittest surface.tests.component.test_captured_checker -v
.venv/bin/python -O -m unittest surface.tests.component.test_captured_checker -v
```

A later independent review strengthens this receiver to six groups: compare the
entire selected site and loop-site identity, not only custody state. Root injected
an ordinal-only fault that left every owner fact unchanged. The original five
groups passed; the strengthened receiver detects all eleven wrong sites. The
additive control first verifies a successful collection with unchanged non-site
facts, so a loader/checking failure cannot masquerade as fault detection.
The published `ba30bab3c` evidence remains the original five-group result.
