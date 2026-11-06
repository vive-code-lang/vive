# Independent captured-worker cases

Frozen before loader implementation. These expected relationships came from
a separate source-only review; they are not observed results.

The following are expected relationships/literals, **not observed results**.
Use tiny hand-authored Python probe members for loader mechanics, and the
existing frozen custody oracle for compiler semantics. Probe modules are a
separate test installation, not extra application/profile features.

| ID | Setup/change | Required result |
| --- | --- | --- |
| L01 | A captured probe defines `STAMP = 'captured-A'`; same-named cwd/checkout module defines `'disk-B'`. Import relatively and absolutely. | Both resolve to the single captured module object and literal `captured-A`; checkout probe never executes. |
| L02 | Put a valid timestamp/size-matching stale pyc for B beside the checkout's A source; also supply malformed/unchecked-hash pyc neighbors. | Captured A still executes. No pyc for these captured members is an input; `-B` alone must not satisfy this case. Trusted stdlib cache behavior is a separate runtime boundary. |
| L03 | Capture installation A, then edit/delete the checkout copies and change checkout HEAD. Reselect A in a new fresh worker. | A remains the used implementation; its installation identity is unchanged. No claim that edited checkout B ran or is fresh. A separately approved B capture has a different member/installation identity, even if its facts/API match A. |
| L04 | Intended `surface` namespace, captured compiler initializer and relative model imports; ask for the same model twice. | Exact declared package kinds/search roots and one set of Binding/Node/Type classes. No duplicate alias module or added namespace location. |
| L05 | Add unknown `surface/__init__.py`, a changed compiler initializer, extra package search path, duplicate logical member or `..`/absolute member path. | Unknown/ambiguous installation refuses before facts. An explicitly approved initializer is executable captured source and changes installation identity; no implicit execution of a disk initializer. |
| L06 | A reviewed probe makes a late import not declared by its install, while a suitable file exists on disk. Repeat for `surface.tools` and emission/native facade names. | Refuse the unknown import; no fallback, automatic allowlisting or partial facts. Imports declared in the real34-member profile remain usable when reached late. |
| L07 | Prepopulate a worker with an old `surface.compiler.model`/finder or attempt to reuse it for a second request. | Worker rejected/replaced with a fresh process before bundle evaluation; no reuse of old module/class/checker/index state. Stdlib/runtime baseline is declared, not confused with forbidden reused Vive modules. |
| L08 | Compile/install A twice in fresh workers under the same qualified Python/config; change optimize/import-root/startup settings in a third. | Same captured members and canonical module names in the first pair. Third is either unsupported or has a different execution descriptor; it cannot silently inherit the first one's evidence. |
| F01 | Through the captured checker/facts path, select frozen A11 relay-return, A04 shadow-continue and A09 owner-free While continue. | Exactly the existing literals: retained incoming owner/retain-to-caller; distinct live-owner versus visible scalar IDs; active loop with empty entry list rather than null. `core_admission` remains `not-run`; no public basis is present. |
| F02 | Frozen R01/R02/R03/R06 semantic/profile negatives and G01 marked origin. Also mutate a checked model after indexing as in the fixed collector controls. | Ordinary recorded diagnostics/explicit ambiguity or stale-index refusal; no valid empty-state substitution. Full unused-body checking remains required. No loader error may be reported as successful Source validation. |
| Q01 | Real qualified compiled query artifact and real retained Reader provider; capture/check and final-resolve its complete snapshot. | Actual artifact handle/blob and original build seal are recorded; provider entry/ordered texts/interface match. No operation, client Core artifact, Reference or native application runs. A mock JSON emitter is not this positive qualification. |
| Q02 | Replace/edit query bytes or retarget its path after capture, retaining the same apparent interface; alternatively mismatch seal/config or request interpreted mode. | Reject/unavailable without facts. Equal interface does not authenticate another artifact. Mode0444 or unchanged stat tuple alone is not the positive immutability mechanism. |
| Q03 | Keep Source/provider bytes and artifact fixed but alter a captured interface field, or return a different valid interface on final snapshot. | Validate schema/roles and reject disagreement. A valid interface change still changes captured dependency evidence; a later mismatch cannot be hidden by the old closure revision. |
| Q04 | Retarget a provider import to an equal-byte canonical neighbor, or change user Source/option/provider bytes after normal collection. | Final freshness refuses; old installation may remain unchanged but the live input capture is stale. No auto-refresh of old selection/evidence. |
| B01 | Remove a required member; exceed member/byte limits; duplicate a logical module; make a late import exceed the allowed set; exhaust reply/Binding/walk budget after a selection is observed. | Bounded unavailable result with no partial facts/evidence. Count all logical source members, loader/adapters, artifacts/config and live dependency files explicitly. No copying or traversal of the Lake output tree. |

For valid interface corruption in Q03, use a manually specified unused public
declaration or another legal field difference, so the test cannot pass merely
because JSON is malformed. For L02, ensure the stale pyc could actually fool a
normal timestamp-based import; arbitrary garbage alone is a weak control. For
L03, use a literal probe distinction rather than changing an oracle answer to
match an observed compiler response. Basic loader probe qualifications and real
query positive qualifications must be reported separately.
