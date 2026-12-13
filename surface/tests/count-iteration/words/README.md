# Counted read-only word spans

A count loop captures its bounds once. Each reached read and conversion
checks the selected span or nominal domain. An early return can succeed
even when the limit exceeds the span.

Run `python3 -m unittest surface.tests.component.test_count_words`.
The [typed workers](../typed/word_counts.vive) and [window client](../typed/words.vive)
replay the twenty original histories through Reference and native C.
They explicitly trap on a failed read, narrowing conversion or window.
The C caller checks the complete backing span and its output sentinel.
The tests also change an imported worker’s body and visibility while
reusing the same client.

## Original qualification

The [contract](CONTRACT.md) and [twenty literal histories](CASES.json) were frozen
at `b6f0386d77c3693bccb376527536efb592316309` before the compiler changed.
The first runtime completed at that base plus captured compiler/fixture contents:
98 commands, all exit 0; 40 Reference and 80 native observations, inline/shared
and GCC O0/O3. Input backing remains unchanged and traps preserve the scalar
output sentinel. All 28 native executables were retired (439,920 logical /
458,752 allocated bytes). This used captured prebuilt Core tools, not a rebuild
or clean-implementation-commit qualification.

Two earlier refusal actors are [explicitly adopted](ADOPTION.json). The first
focused run failed on the harness's implicit profile and public-loader versus
Linked API inventory comparison; those harness mistakes were corrected. The
first broader run failed on those two intended admission changes. Preserve the
original logs; later passes do not erase them.

Original parsed groups and actual reconstructed Linked inventories are checked,
including unused declarations, metadata, modes and rooted graph constraints.
Source/refusal regressions cover missing authority, poisoned partitions, hidden
records, prototypes, carriers, mutation modes, multiple roots and induction
binding rules. Providers, forwarding, resources, host, records, mixed Bytes and
stored/escaping word spans remain excluded from this composition. Existing
word-window and full-word count qualifications retain their own pins and limits.

```sh
python3 -m unittest surface.tests.component.test_count_words -v
python3 surface/tests/count-iteration/words/runtime.py /tmp/vive-word-counts --head "$(git rev-parse HEAD)"
```

The runtime checks exact HEAD, captured inputs/compiler and Core executable
identities throughout. It copies its inputs and saves every subprocess receipt.
Run only while those paths and HEAD are stable. No Rust build, Core source/ABI
change, span-length inference, arbitrary full-range loop execution, native
correctness theorem or whole-agent efficiency result follows.

The immutable [private release](https://github.com/vive-code-lang/vive/releases/tag/evidence-2026-11-05)
retains `counted-readonly-words-linux-20261113.tar.gz`: 191 files / 1,059,134 bytes
(197,277 compressed), SHA256
`93a75215b15d5b54a6b83da7fd3c07a7f0eef1f79a74cc4509e8a5abe899963c`.
All 49 compiler and six captured fixture/producer identities match implementation
`a7cce20df`; the five frozen Source/contract/literal files remain exact. The
original dirty working diff, focused/regression/unit failures and later passes,
fourteen identical CLI products, full observations and cleanup survive.
Outer process exits are Root-confirmed direct tool receipts, separate from saved
report/log outcomes; no independent outer exit sidecars or baseline transcript
were saved. Fresh download, exact member bytes/modes/digests, catalog restore and
optimized saved inspection exit 0; the saved reader executes no target.
[Compact retention summary](../../../../docs/research/results/counted-readonly-words-linux.json).

```sh
python3 scripts/artifacts.py restore counted-readonly-words-linux --from release
python3 -O .research-cache/evidence/pattern-in-scope/counted-readonly-words-linux-20261113/review_saved.py \
  .research-cache/evidence/pattern-in-scope/counted-readonly-words-linux-20261113
```
