# Callable effect bounds

Warranted: Surface S-EFFECT-001 (SPEC.md:6776-6796) requires callers to cover a declared spawn bound even when the callee body currently performs no spawn. The compact query otherwise provides a usable-looking expression while concealing a real caller obligation.

Package Interface.Member.effects survives api/fromApi (Interface.lean:208,230), forwarding (364), and the checked signature table (Resolve.lean:141). Package/Signature.callableInfo currently drops it. Existing Driver.ScalarSignature also omits this obligation. Driver.SignatureJson needs only a default-empty effects list, serialized only when nonempty. This preserves all existing pure row bytes/schema while retaining the canonical API's separate explicit-empty vs omitted annotation rules.

For source monomorphic functions, read p.checked.types.signatures[name].effects, already populated by Effects.check at Pipeline.lean:37. Effects.lean:18-52 propagates declared and transitive spawn and updates that table. Reporting only fn.effects would still hide the inferred spawn requirement of private local functions that this query lists. The proposed code exposes these existing checked facts; it adds no new inference, capability, bound, admission rule or native authority. Numeric schemes remain effect-free under their existing parser/preflight gate.

The /tmp-only effects.patch proposes three narrow source hunks. HEADER_EFFECTS.json and EXPECTED_EFFECTS.json are independently hand-authored raw JSON for choose effects=["spawn"] and an unchanged pure maximum scheme. effects-source.vive/CASES.json provide source declared/private-inferred/pure/explicit-empty expectations. The original fixed pure packet was read only and remains untouched.

No compiler, target, tests, Git writes or tools mutations ran. Scratch creation commands exited 0. Patch and fixtures remain uncompiled/unrun for root's guarded follow-up.
