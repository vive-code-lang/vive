# Next candidate: source-bound queries on the existing compiled tool

The source-only experiment preserved behavior but saved only about 2% of whole
edit-to-object time. The earlier compiled-interface study already demonstrated
warm-query gains and substantial first-build/disk costs. Extend that existing
opt-in to exact source-bound snapshots; do not claim its warm advantage as a new
backend discovery. This protocol is a proposal pending Core's interface handoff.

## Requested Core boundary

`declarations --snapshot FILE` should emit the same version-1 envelope as the
existing Surface adapter: `version`, canonical `entry`, ordered exact
`sources: [[path,text], ...]`, and the complete checked public `interface`.
`declarations --sources FILE` should emit only the identity envelope, with no
declaration authority. Both use Core's existing loader. Preserve ordinary and
`--within` query behavior; neither new shape requires a lexical/private variant.
The interpreted script and existing compiled executable should share semantics.

Loaded source rejection remains 65 for a checked snapshot. Usage, build, I/O,
signals, timeouts and malformed envelopes remain tool failures. A source-only
query may load invalid source, but cannot validate or authorize it. No old-tool
fallback, Python import resolver, separate compiled binary, metadata cache or
provider operation is permitted by this proposal.

## Surface receiver

Keep the ordinary interface transport unchanged. Add only explicitly selected,
allowlisted query shapes after Core supplies the interface. A custom Lean
script must not become an arbitrary compiled command. Refresh the selected
dependency and hold the existing query lock across refresh and query. Carry the
engine into the final rechecks; an old or missing snapshot route must fail.

Decoding keeps exact source bytes, canonical path order, budgets, final disk
checks and complete unknown interface fields. Full checked rechecks stay the
control/default. The editor still binds Surface plus provider source closures,
rechecks immediately before publication and preserves every durability/race
boundary. Query engine identity is not a compiler or foreign-behavior pin.

## Qualification and measurement

First require exact decoded envelope and actual edit-reply equality between
engines. Replay the frozen private/unused/transitive source changes, restored
mtime, symlink retargets before/staged/inspection, post-loader mutations, invalid
Core, missing files and refresh failure. Reuse actual competing-writer/crash/
fsync controls and the independent pure/physical Reference/native histories.
Retrieving `u8` metadata must not widen it into a Surface word call.

Then compare eleven balanced seeded rounds per fixture and engine on one clean
source/tool base: fresh-process inspect/apply, public shared export using the
same explicitly selected engine, Core admission, C emission and O2 object. Full
checked rechecks run in both arms. Charge all four snapshots, dependency refresh,
locking, actual requests/replies, complete disclosed source/observer context and
all required stages. Core/maps/C/object bytes and public replies must match.
Retain failures; no unrelated builds/tests run during timing.

Record the existing executable's bytes and source revision before and after
the capability addition. Keep prior cold measurements at their actual pins.
Any new empty-cache study needs an isolated ignored checkout, without deleting
the active compiler cache. Warm gains alone cannot justify changing the default
or hiding initial build time, memory, cache footprint or executable bytes. No
whole-agent token, deployment-size or full-parity claim follows from this study.
