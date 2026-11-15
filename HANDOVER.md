# Vive recovery checkpoint

Continue autonomously on main; no owner pause. Root owns index, HEAD and staging.
Read Surface STATE and machine-local instructions for active qualification holds.
No active runtime hold at this checkpoint.

The buffered-writer profile uses existing Source/Core owner transitions.
Frozen logical packet `e35357b31`, wire `469980c2b`, Source/Core `b8d0febd3`,
actor `b948211e1`, corrected receiver `c56e4e0ab`: 16 scripted Reference and
32 pointer-native O0/O2 observations, five Source refusals, two missing grants,
two same-score semantic faults detected. Of 107 commands, 100 exit 0, two
expected exit 1, five expected exit 2; runner/supervisor 0. First receiver
`8522ca772` failed native compilation after eight Reference matches; preserved.
Raw: `/tmp/vive-buffered-writer-qualified{,-fixed}-20261115`.

Native data/events are observed independently of scores. Pre-write refusal keeps
Dirty/data; explicit discard and terminal errors consume. Partial/uncertain writes,
durability, SDK and general RP-01 remain unqualified. Six owned ELF products
retired (163,840 allocated bytes); no Rust outputs. Active shared Core cache
(~2 GiB) retained. Paired draft 210 / contract 221 adds evidence only; no new
Source/Core rule, ABI, permission or source-lock change.

Next: four independent acquisition/queue-refusal histories for the implemented
Open/Queue/QueueClose ordinary arms. Original eight logical/wire cases remain
immutable. BufferedWriterCases owns scratch manual additions; BufferedWriterNative
owns scratch actor extension only. Root integrates receiver and docs. Prefix/suffix
progress comes after these ordinary outcomes; never relabel a partial write as
zero progress. #78 owns this profile; #432 retains broader task gaps.

Setup completion `4b23f656c` / `885319776` separately passes 113 focused methods
per Python mode, 12 Reference / 32 native and all 48 commands exit 0. Full
`f4bed83fe` passes 2,856 tests / 541.850 seconds, actual test/supervisor 0 and
stable HEAD; it precedes setup completion and writer. Matching raw plus the full
run are retained at `7fed40b56`; Words raw at `c649bf9ea`. Newer raw retention
remains pending. Last published `fa3d5d6fe`; later focused commits need publishing
and verified Discord notice. Atlas 8791 is stale at draft 207; 8787 is another
project. No full-language completion, native theorem or performance/token claim.
