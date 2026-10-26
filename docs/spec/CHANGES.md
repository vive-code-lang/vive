# Specification changes

## 0.1-draft.2 - contract revision 2

The Core target now documents typed word and byte views, explicit resources and recursive disposal requirements, scoped read references, indexed moves, structural ordering, stable sorting by a key with an independent payload, and bounded pure-word native tabulation. Typed hexadecimal operands and additive exit lists remain separate from the ordinary System grammar. The byte-view C entry has explicit interval admission, partial-write and host-lifetime boundaries; typed references do not cross that ABI.

Surface grammar and semantic contracts are unchanged. Its host-target description identifies the separate Core C route, while automatic Surface lowering remains unimplemented. All VC/SF/RP identifiers and the SSH worked example are retained. A sealed library receipt does not close the generic same-shape protocol gap. Native and library optimizations retain their own proof and measurement boundaries.

Source review records now use Git revisions and reviewed file paths instead of custom source hashes. The spec and browser runners no longer hash source or assets. Generated-document parity, grammar/link checks and functional fixtures remain. Historical measurement reports retain their original provenance; no old run is represented as a new conformance run.

The subsequent `86c2fde` review adds the implemented synchronous `mutbytes`-to-`bytes` call admission to VC-005. Repeated actuals require exclusively read-only formals; normal success or refusal restores the caller's original access without a backing copy. The existing shared-read/exclusive-edit contract, host ABI and Surface grammar are unchanged, so edition and contract revision remain the same. The independent replay covers eight Rust-owned buffer cases with Clang and GCC (16 native calls), including refusal, prior writes, result canaries and post-return access. The shared conformance manifest includes accepted read reborrowing and rejected mixed reader/writer aliasing.

The `9dcc5f5` review documents the bounded shrinking-window analysis and its reference-interpreter theorem in VC-016. Source, grammar, outcomes, ABI and Surface obligations are unchanged, so no companion semantic change or contract revision is needed. Independent source/emission mapping carries 7,320 native and 80 reference invalidation observations to that commit; those checks are distinct from the earlier full spec conformance run and from performance measurements.

The `b4877e0` Core review adds literal-table and packed-byte map declarations plus checked `divmod`. Tables preserve their input on an out-of-range lookup; maps distinguish preflight refusal from a completed output prefix; division reads both inputs before either destination changes. These are additive Core profile forms under the existing outcome, loan and backend contracts. Existing source meaning and the host ABI are unchanged. Surface grammar and automatic lowering remain unchanged and pending. The expanded conformance run at that revision passes all 19 fixtures, 23 bounded sum inputs, two native storage programs and four Rust-host inputs. Fresh Chromium checks cover both generated references in both themes at four viewport widths, plus reader, keyboard, clipboard, motion, print, no-JavaScript and local-file flows. Earlier reports remain in Git history.

The `20ea3c0` review documents multiple named C word results, captured and in-place byte maps, and `u24le`/`u24be`. C output pointers follow formal declaration order and are published together only on success; byte writes retain their existing partial-write policy. Maps copy the original captured word for each element and preserve an unprocessed element on refusal or fault. Existing single-result signatures and source forms retain their meaning, so the shared outcome/loan contract and edition remain unchanged. Surface's target description is updated without adding Surface syntax or claiming a connector. The conformance cases exercise captured 24-bit maps and the existing named-output reference/native suite.

## 0.1-draft.1 - contract revision 1

Initial paired Surface S0 and Core C0 reference, reviewed against published Core `890b83c3fca094e27f3a068ed9e2498235c3391a`.

- Surface S0 supplies a concrete candidate grammar: keyword-free function declarations, `:=` bindings, explicit boundary access, domain contracts, compositional results, resource scopes and structured tasks/traversal. These are review/authoring candidates, not a production syntax freeze or an implemented frontend.
- Core C0 documents ordinary System/linked resources, the separate typed-storage source route, public read-only Rust-host export and the traversal Plan API without merging their value universes or proof boundaries.
- Twenty shared VC rules connect meaning, outcomes, custody, validity, effects, concurrency, host admission and compiler/runtime obligations. All 42 retained features and 24 resource profiles remain mapped; the full SSH worked example is preserved.
- Generated HTML editions share the approved Yuzu identity, navigation, local search, theme controls, code copying, printable layout, diagrams and a conceptual GIF with a static alternative.
- Static parity/source-drift checks and public Core conformance fixtures make future updates reviewable. The numeric counterpart is hand-authored, not generated by Surface. Automatic source-to-Core connectors, the half-token authoring result and full application parity remain pending.

Compatibility impact: this edition introduces documentation and acceptance fixtures. It does not change Core semantics, its implementation, the root numeric frontend or public CLI routing. Earlier syntax research remains available as controls; S0 does not silently replace it in an executable.

Interface review at `53a13955a1a7b807971545ec61e10f88496dbc81`: Reviewed derived checked key procedures and template invalidation, allocator-refusal preservation, and the generic same-shape protocol phase/instance source gap at 53a1395; both specs retain their distinct implementation/proof limits.

Interface review at `491013d565a2f0d0748383d7e9bf9839ec1ea008`: Reviewed the only Core interface delta since 37b7edc: 86c2fde synchronous readonly byte reborrows in Check, Native and ByteRanges, with independent admission/source review and 16 Rust-host calls. Surface lowering remains pending; earlier full conformance and browser reports retain their original revision.

Interface review at `0c0cdc66b5924646aefc5bfbabba20766f7b03c0`: Reviewed 9dcc5f5 shrinking-window selection, invalidation and original-interpreter load theorem, with independent final-source/emission mapping for 7320 native and 80 reference observations. Added its four proof modules to the source inventory. Semantics, Surface lowering and ABI remain unchanged; performance and full spec conformance retain separate evidence.

Interface review at `b4877e0aa9ad4ccb40dd8fea65523ec38ac84eb2`: Reviewed b4877e0 additive literal-table, packed-byte map and divmod syntax, admission, reference behavior and native boundaries. Added their three implementation modules to the source inventory. Existing Surface grammar and lowering remain unchanged; independent runtime checks are recorded separately.

Owner clarification after `d3a8741`: 2x token efficiency against idiomatic direct Core is the minimum acceptance gate, with continued improvement beyond it and failure-inclusive task accounting. Updated Surface VC-019 and SF-042, the active plan and agent context. Core VC-019 was reviewed: its checking/runtime rules remain compatible and unchanged; this is an evaluation-policy clarification, not new language behavior, a measured result or a connector. Edition and contract revision are unchanged.

Interface review at `be7b505fd931064fb41bbf931c401ee5309db69f`: Reviewed the 423cbc8 conditional byte-call loan theorem, positional resolver connection and unchanged admission behavior. Added ByteCalls to the source inventory. Type substitution, execution restoration, host provenance and native refinement retain separate evidence; Surface lowering and the paired contract revision remain unchanged.

Interface review at `20ea3c0f0de6dcbbef9d59783f8d16520565b515`: Reviewed 20ea3c0 named C output ordering and transactional publication, captured/in-place byte maps and exact three-byte layouts. Existing source forms and shared outcome/loan contracts are preserved; Surface syntax and automatic lowering remain unchanged.

Interface review at `4026d0cb3227ce8b2f9342dbdb1a0f324e0b8fb7`: Reviewed 4026d0c bounded word-range selection, ordered call restoration, conditional reference load/store theorems and outlined checked fallback. Added four proof/analysis source paths. No source syntax, host ABI or Surface semantic change; native rendering and pointer validity remain separate.
