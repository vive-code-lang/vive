# Next candidate: source-bound queries on the existing compiled tool

The source-only experiment preserved behavior but saved only about 2% of whole
edit-to-object time. The earlier compiled-interface study already demonstrated
warm-query gains and substantial first-build/disk costs. Extend that existing
opt-in to exact source-bound snapshots; do not claim its warm advantage as a new
backend discovery. Core supplied its exact mode patch, applied with Mogball
authorship at `2ff9ccb2`. The matched workflow is qualified below.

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

## Qualified warm result

At `a7983413` with `2ff9ccb2` Core tools, the existing compiled opt-in completes
the two workflows about **2.40× faster**. The
[raw record](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/provider-bound-edits/compiled/compiled-matched.json)
contains four preflights and all 44 measured samples. All Core, maps, C and
object bytes match, as do actual public replies and disclosed context. Four
checked snapshots, their refreshes, and the selected public export engine count
in both arms. This extends the earlier compiled-query study to source-bound
editing; it does not establish a language token-efficiency result.

| Complete warm median | Interpreted | Compiled |
| --- | ---: | ---: |
| Ticket elapsed | 2,227.5 ms | 927.9 ms |
| File elapsed | 2,228.8 ms | 930.1 ms |
| Ticket child CPU | 1.750 s | 0.521 s |
| File child CPU | 1.750 s | 0.520 s |
| Ticket maximum reported stage RSS | 460,520 KiB | 143,320 KiB |
| File maximum reported stage RSS | 460,460 KiB | 143,192 KiB |

Paired compiled/interpreted elapsed ratios span 0.405–0.455 and 0.396–0.426.
These are observed paired ranges, not confidence intervals. RSS is not
simultaneous whole-tree memory. Disclosed totals are 774/780 tokens interpreted
versus 774/778 compiled for Ticket, and 1,442/1,446 versus 1,442/1,444 for File
(cl100k/o200k). The two-token o200k difference is the spelling of the explicit
engine argument. Actual replies and source context are identical.

The [local executable comparison](../../../docs/research/results/provider-bound-edits/compiled/binary-delta.json)
records 30,603,472→30,637,512 bytes: **34,040 bytes added** to the existing
developer tool, with no second executable. This is a plain local file-size
comparison, not a complete compiler distribution or application deployment.
Core's separate host reported its own delta; these local figures retain their
actual bases. Earlier cold measurements remain historical, not a fresh
empty-cache qualification of this source.

The compiled route passes eight source-closure controls, nine transaction
controls and six exact peer stale/inspection cases. Pure-owner execution passes
48 Reference/144 native observations. Physical-file execution passes
72 Reference/216 native observations and 144 real opens/closes, including fatal
sanitizers. The original Python adapter, interpreted Core flags and compiled
flags also produced equal decoded envelopes in the local preflight. Core's
separate twelve-query byte-exact comparison remains peer-reported evidence.

Keep interpreted/full-check defaults. The explicit internal
`core_query='compiled'` option is qualified for these fixtures. Source changes
initially triggered a duplicate Projection build/write failure; the locked
targeted retry passed. Logs are retained privately and Core owns the build-graph
review. No failed refresh falls back to stale metadata. Public resource-editor
admission and complete selected-context/agent-task work remain separate gates.
