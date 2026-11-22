# Provider-backed std.search adoption packet

Freeze-first packet for the provider-backed `std.search` facade adopted at
`9d75688d7` (private named-sum prototypes bound to the Core `lower_bound`,
`upper_bound` and `binary_search` span procedures). The packet freezes the
mode-dispatched [Source client](application.vive) and [46 hand-derived frozen
rows](CASES.json) before the runtime qualification run, per the Sol ruling's
freeze-first plan. [QUALIFIED.md](QUALIFIED.md) is a draft placeholder until
that run completes.

## Supply requirement

Checking any module that imports `std.search` requires the Core search
provider because the private prototypes are checked even when unused:

```sh
surface/vive check <staged>/application.vive \
  --core-library core/std/search.vive --lake <pinned lake> --core-query compiled
```

The checker resolves `import std.search` relative to the checked file, so a
standalone check needs a staged project with `std/search.vive` beside the
client (the existing `surface/tests/stdlib/search/check.py` staging pattern).
The same supply flag is required for `surface/vive api` and
`surface/vive emit-core-export`; without it both reject with `S_LIBRARY`
("private Core prototypes require a checked provider").

## Client and frozen rows

The `run(view input:Words, mode:Mode, key, first, last)` entry publishes one
flat `Complete(tag, a, b)` tuple (four observed words with the variant tag):

| Mode | Members exercised | Payload |
| --- | --- | --- |
| 0 | `s.bounds` on the root | bounds tag, lower, upper |
| 1 | `s.lower`/`s.upper` beside `s.find` on the root | find tag, find pos, member tag |
| 2 | `s.bounds` on the child `input[first..last]` | bounds tag, lower, upper |
| 3 | `s.lower`/`s.upper` beside `s.find` on the child | find tag, find pos, member tag |
| 4 | `s.lower`/`s.upper` on the empty child | bounds tag, lower, upper |

Bounds tags follow the `Bounds` declaration order (Missing=0, Found=1); find
tags follow the `Search` order (Ok=0, Err=1) with the Err payload carrying the
insertion index. Refused child geometry (first>last, last beyond the root
length) refuses the export and publishes no words.

All 46 rows reuse the frozen histories exactly: the sixteen original
word-search literals at `c269f2a1382e64b73eafaf39dcb7816d66ac4e86` (blob
`cfbcde6e5dcda6aa434ad9b09762d442d500614a`) and the eight window geometries of
`surface/tests/stdlib/search/CASES.json` at the reviewed HEAD `9d75688d7`
(blob `6cb8858d1bcd39a62215aeaf529bc4e53fe7ac59`). The bounds rows republish
the frozen `(tag, lower, upper)` tuples; the find rows project them through
the ruling: Found publishes `Search.Ok(lower)`, missing publishes
`Search.Err(lower)` (the shared insertion index), and the member tag repeats
the membership rule. No new numerical holdouts.

## Runtime qualification harness

Runtime qualification replays through the existing search harness
(`surface/tests/cross_layer/word_tape.py` driving
`surface/tests/libraries/word-spans/SpanReference.lean` and the typed native
route), which already drives `Words` spans through `HostInput.span`. The
harness needs one supply adaptation after the facade adoption: its
`surface/vive check` and `emit-core-export` calls do not pass
`--core-library`/`--lake`, so they now exit 2 with `S_LIBRARY` before any
observation. The packet does not modify the frozen harness; the qualification
run must add the flag to those two calls (or drive the identical commands
directly) and otherwise replay unchanged. The harness refusal expectation
(`ok=false`, no words, `fault=null`) already matches the packet's refused
geometry rows.

## Probe validation recorded before freezing

Preparation probes (not the frozen qualification run), all exit 0:

- Facade admission: the adopted facade plus the frozen three-module client
  check with the Core provider.
- Client admission: `application.vive` checks under `scalar-0-readonly-words`
  (8 declared functions); `surface/vive api` prints the `Report` sum and the
  `run` signature.
- Exports: `emit-core-export` succeeds in both `inline` and `shared` modes and
  both emitted programs pass Core admission (`checked 13 procedures`).
- Reference: 92 observations (46 rows across inline and shared) through
  SpanReference match every frozen row, with exactly the three expected
  geometry refusals and no faults.
- Native: 184 observations (46 rows across inline/shared x GCC O0/O3) match
  every frozen row with canary backing intact and sentinel outputs preserved
  on refusals.

The frozen expectations were derived by hand from `core/std/search.vive`, the
adopted facade and the reused frozen indices before these probes ran; the
probes confirm them and never supply them. These finite probes do not broaden
provider authority or establish database parity.
