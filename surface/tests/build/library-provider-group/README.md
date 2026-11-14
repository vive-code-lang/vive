# Frozen-provider native groups

Package several public entries against one frozen checked provider:

```sh
./surface/vive build-lib surface/tests/build/library-provider-group/source.vive \
  --entries run raw --core-library surface/tests/build/library-provider/provider/root.vive \
  --core-query compiled --lake /absolute/path/to/lake --output /tmp/new-provider-group
```

This composes existing staged provider authority and per-entry native headers.
The entire original Source/provider graph is captured once. Core rechecks its
separate staged files, and every selected API/entry plus exact binding plan must
agree before native generation. Final completion checks original and staged
freshness. Invalid structural selections and conflicting flags refuse before
provider query. The Source-only and single-entry paths stay available.

Only ordinary word/scalar-outcome and retained readonly Bytes/Words plans are
admitted. Existing owner/host/mutable/variant/operation/native-record and foreign
trust limits remain. No source-level or handwritten C ABI is introduced.

## Independent packet and current evidence

The packet was frozen at `3e82b4c34` before production changes. Both Source graphs
checked successfully against their actual Core providers. Eight word assertions
reuse four old inputs across distinct scalar/Result APIs. Nine UTF-8 assertions
reuse earlier meanings with one additive window context; the original 33+6+33
cohort stays separate. [Adoption](ADOPTION.json) preserves the earlier #405
provider refusal and records this bounded extension without rewriting history.

Two actual development bundles and independent generated-header C consumers pass
all 17 assertions, including ordinary truncation error0 distinct from trap.
Forty-one affected methods pass normally and under optimized Python; 81 units
pass. Synthetic metadata controls reject a changed second API, entry identity
or binding list; these do not establish authoritative native qualification.
The complete frozen native/ABA/freshness receiver is next at a stable revision.
No code-sharing, native theorem, speed, size or whole-agent gain is claimed.
