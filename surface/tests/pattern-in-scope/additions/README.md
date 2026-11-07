# Additive informed shape controls — unrun

Separate from the original six programs/32 policy answers and exact budget files.
preservation.json records the unchanged pre-addition Git blobs of all seventeen
main source/API/case/budget files; it is a byte-preservation receipt only.
No compiler/parser/helper import, queries, tests, build, Reference/native or model
request. These are new manual source/API/behavior controls, not target feedback
or held-out evidence. Both literal policies have a complete Source pattern and
an independently written ordinary explicit-match counterpart for each shape.
No generated Core, new provider implementation, grammar, default, ABI or runtime.

## Seven shapes and twenty manual histories

- err-tag: selects Err(e), not arm0/Ok. ReadErr7/0 reaches the tail. ReadOk7
  instead takes the fallback; cleanupErr9 yields keep0/replace9. When the selected
  Err7 tail EXPLICITLY closes and close returns Err9, both policies return Err9:
  selecting Err as data did not create a pending function error. Do not invent
  implicit lossless error accumulation.
- discard: Ok(_) still validates the produced Byte. ReadOk7 returns Ok0, but
  produced Byte64 must trap despite the unused selected payload.
- local-result: a single retaining read produces local reply; the pattern RHS
  is that copyable Result NAME. Preserve its prefix binding, evaluate the read
  once, and guard a produced readErr64 before fallback. Err7 can explicitly map
  to0, with keep/replace cleanup9 divergence.
- bool-payload: Source declares read success Bool over the SAME existing ordinary
  Core word carrier. Values0/1 are ordinary Ok; produced2 traps. Public result is
  Result[Bool,Code], still ordinary two-word transport, no new host ABI.
- different-errors: ReadCode0..63 differs nominally and numerically from enclosing
  Code0..255. Public input64 is VALID. Produced readErr64 still traps under
  ReadCode before fallback, while readErr7 may explicitly map to ordinary Err64.
  Cleanup carry keeps the enclosing Code; the produced-payload guard keeps the
  RHS ReadCode. Selected API omits ReadCode, but dependencies cannot omit it.
- recover-after-close: terminal fallback first consumes h via explicit close,
  then returns Ok0. CloseErr9 propagates before recovery under BOTH policies;
  malformed successful Done1 traps AFTER consumption with no second close.
  R10's success return with h still live remains invalid; success itself is not
  prohibited. Its one-word work_code input is retained for the existing typed
  observer contract; no zero-input adapter is assumed.
- prefix: pure scalar ready_work can return Err7 BEFORE the pattern. On refusal
  there is zero read and exactly one cleanup (keep7/replace9 on closeErr9). On
  success the RHS read occurs once and returns Ok7. This tests the existing
  propagation-success continuation recursively reaching the tracked pattern.

cases.json contains full Reference/REPORT3/physical/event/custody literals for
all20 histories and both policies. Events are only the existing raw Reader
observer events. Private scalar helper calls are not invented observer fields.
Prefix zero-read rows still close the exact opened FILE/token1. Native false
alone does not distinguish SourceTrap/CoreFault; Reference fault classification
and guard/cleanup checks remain separate. Existing7a/5d/Result2 pins are inherited
from the original contract; Root must independently select actual current tools.

api.json and fourteen canonical companions contain exact manually declared full/
selected APIs, check function counts and mechanical SHA256 fingerprints. The
full standalone API includes private Done and every declared domain. Selection
retains only public parameter/result domains. Both policies/treatments share
each shape's API. No compiler output was used to choose those expectations.

## Placement and owner boundary

placement.json supplies three complete, otherwise ordinary source examples and
Root-selected S_SCOPE exclusions: pattern before acquisition, after close
(scalar helper RHS avoids masking with use-after-consume), and nested under if.
These are prospective INITIAL profile choices, not old diagnostics or permanent
language restrictions. DECISIONS.md records the choices before freeze. Direct placement
after the single marker and before consuming that marked owner is the first
main profile; after does not mean adjacent. Scalar prefix and local-result pairs
are deliberate positive controls. Existing unmarked/nested pattern and ordinary
match/loop/imported profiles elsewhere remain unchanged.

OWNER-GUARD.md records a small typed context in the existing ownership walk,
using actual OwnerCall/TransitionCall/owning-result representations and the
transitive Source call graph, not syntax/name guesses. Newly mixed functions
have one live Source owner; other profiles keep their rules. Defer profile
violations until normal type/pattern/custody validation so existing causes are
not hidden. DECISIONS.md selects one simultaneous live owner, S_SCOPE at an extra
direct acquire, existing S_RESOURCE for an acquiring scalar helper, and S_SCOPE
at any explicit taking call in the pattern prefix. admission.json and its six
policy-specific sources independently freeze those three admission-only causes.
Typed owning-variant/transition closure coverage remains metadata-only here;
missing-provider failure cannot count as such coverage. No one-open-observer
native replay is proposed for the extra-acquisition controls.

Capture IDs only in check_parsed after parse; markers/private checking must retain
the tracked objects, selected tags and exact one-use association. No public basis
or compiler installation change is implied. Root reviews/freezes the additive
packet before implementing; all original artifacts retain their historical
classification. No2x/performance/native theorem or whole-agent claim follows.
