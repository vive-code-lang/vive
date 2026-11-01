# Structured-word declaration acceptance

**Frozen acceptance contract; Source probes and receiver remain unrun.** This
continues the [normal admission prerequisites](../ADMISSION.md) after the
[argument execution and mutation gates](ARGUMENTS.md). It changes no default
loader, syntax, Core behavior or paired specification.

[declarations.json](declarations.json) contains 24 literal Core/Source pairs.
Every Core provider passed its actual public checker and declaration query
before any Source probe. This validates input fixtures; it does not derive
Source expectations from the frontend under test. Do not replace real Core
queries with hand-authored interface JSON in the receiver.

Three positive internal controls cover separate outputs, a shared both-exit
word and genuinely empty alternatives. The 21 refusals distinguish input-name
and count mismatches; missing, extra or unused vacant outputs; nominal,
resource and byte-view inputs; generic/key/order constraints; private or missing
providers; a reserved generated name; public/inferred prototypes; wrong/extra
alternatives; and an outcome-valued input.

These providers are valid Core. Refusal means the narrower Source connector
cannot use their declared boundary. Ordinary Source numeric annotations cannot
grant resource, view or generic authority. Empty sum alternatives reconstruct
no implicit singleton word. An ABI-shaped record is still a nominal record.
Query visibility and every vacant formal matter, even if an implementation
never takes one of its ordinary exits.

Freeze exact diagnostic codes, preserving early `S_SIGNATURE`/`S_UNSUPPORTED`
checks instead of calling every refusal `S_LIBRARY`. The normal loader still
refuses every candidate: actual `check` and inline/shared emit commands must
produce the expected code and publish no normal Core/map files. This gives
72 planned normal CLI refusals. Internal probes must accept exactly three and
refuse exactly 21, using the actual queried declarations. Emit and re-admit all
six storage/call forms for each positive control with nonempty source maps.

Retain portable commands, source/Core, queried interfaces, APIs/maps, diagnostic
spans and refused-output absence. Add evidence-corruption controls. A crash or
partial receiver is not qualification. The existing argument runtime remains
at its own pins; this is declaration admission evidence, not another runtime,
native-proof, performance, deployment-size or whole-agent efficiency result.

Fault, provider/edit/grant freshness and host authority remain separate gates
before any normal structured-word loader change.
