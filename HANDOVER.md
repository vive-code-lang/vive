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

Acquisition gate `c3f0afac4` passes original8+additive4: 24 Reference / 48 native,
140 commands exit0 +2expected1 +5expected2; runner/supervisor0. No Source change.
Open errors create no owner/file; queue errors retain Clean until consumed close.
Raw `/tmp/vive-buffered-writer-acquisition-qualified-20261115`; Q in acquisition/.

Known-prefix gate `7b5ad55b2` passes original8/acquisition4/prefix4: 32 public
Reference /64 native, eight private symbolic state observations on reused four
contexts, three native same-score faults and one symbolic same-score fault.
200 commands:193zero+2expected1+5expected2, runner/supervisor0. Duplicated prefix
actually produced [12,12,201] instead of [12,201] with the same report. Raw:
/tmp/vive-buffered-writer-prefix-qualified-20261116. Q in prefix/QUALIFIED.json.
Seven ELF products retired (217,088 allocated bytes). Source program unchanged.
Explicit requested count1+adapter stop, not OS errno/arbitrary short return.

Owner requested Fable 5.2 independent direction review. CLI review is RUNNING:
/tmp/vive-fable-direction-review-20261116. Explicit model
claude-fable-5-2,max,read-only Read/Glob/Grep,noMCP/no builds/writes. Verify modelUsage
before attribution, inspect recommendations, then update Surface/Core plans only
where supported. Root has not edited those plans while review reads them. Shared
AGENTS excludes local credentials; prompt forbids private paths.

Next concrete gap: consuming-owner to three-arm owning variant Source binding.
Scratch feasibility /tmp/vive-writer-uncertainty-feasibility-20261116/NOTES.md;
variant_call currently needs retained words, ordinary owning sums onlyOk/Err.
A scalar Core factory can expose the variant but shifts lifecycle intoCore. No
new admission claimed. #78 owns profile, #432 broader task gaps.

Setup completion `4b23f656c` / `885319776` separately passes 113 focused methods
per Python mode, 12 Reference / 32 native and all 48 commands exit 0. Full
`f4bed83fe` passes 2,856 tests / 541.850 seconds, actual test/supervisor 0 and
stable HEAD; it precedes setup completion and writer. Matching raw plus the full
run are retained at `7fed40b56`; Words raw at `c649bf9ea`. Newer raw retention
remains pending. Last published `2d03dfdce`; later focused commits need publishing
and verified Discord notice. Atlas 8791 serves draft 210 (1173 HTML pages, static checks0); 8787 is another
project. No full-language completion, native theorem or performance/token claim.
