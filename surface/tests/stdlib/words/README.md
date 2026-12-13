# Readonly word traversal

[std.words](../../../../core/std/words.vive) scans a span in any order.
`count` counts equal keys. `total` refuses on unsigned overflow. Both
return zero on empty input. `find` returns `Some(index)` for the first
match or `None` on a miss. The index is relative to the supplied span.

The [client](client.vive) passes whole spans and subspans. Its
[policy](policy.vive) maps the optional result to the two words in
the [24 frozen cases](CASES.json). A miss succeeds with two zeros.
Reversed or out-of-bounds endpoints refuse.

<!-- vive:run -->
```sh
./vive run surface/tests/stdlib/words/client.vive --entry window_find --inputs span:8,4,3,4 1 4 4
```

```json
{"status":"ok","result":[1,0]}
```

## Replay the cases

```sh
python3 -m unittest surface.tests.component.test_std_words surface.tests.component.test_word_tape_observer
python3 surface/tests/stdlib/words/check.py /tmp/vive-words
```

Choose a fresh output directory. The [runner](check.py) checks the
original source and a relocated bundle through Reference and native C
at `-O0` and `-O3`. It records results in `report.json` and checks the
full backing array and untouched refusal slots.

## Earlier implementation

The [original client and replay](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/stdlib/words/README.md) used the
[draft contract](CONTRACT.md). The results below describe that revision.

Twenty-four independent literals and the client/policy graph were frozen at
`fb5a4c8a95542b1b4356daf504926b08999fbfe1` before implementation. First runtime
fails at Source admission because the implementation wrote `Missing` instead of
`Missing()`; preserve that receipt. After that source correction, the second
actual runtime exits 0/report passes:85 commands,48 Reference/96 native
observations, both normal modes and GCC O0/O3. All24 temporary libraries were
retired after the consumer process exited:358,896 logical/393,216 allocated bytes.
Three Source/API component methods pass normal/-O. The test helper is the
existing typed word-tape observer, whose separate consumer mutation controls
retain their original qualification.

The immutable
[evidence release](https://github.com/vive-code-lang/vive/releases/tag/evidence-2026-11-05)
retains `stdlib-words-linux-20261113.tar.gz`: 181 files / 1,518,325 bytes
(327,008 compressed), SHA256
`566bfe1279ef2fb84316549bae799119ed3eb4aedd6df4a53f6dc20f820d7272`.
Both attempts retain all 57 captured identities; the successful capture matches
implementation `2cfcece40`. Only the module's `Missing` to `Missing()` correction
separates them. Frozen inputs, the first S_NAME failure, full observations and
cleanup remain separate and exact. Outer process exits are Root-confirmed direct
tool receipts rather than independently saved sidecars; reports/logs retain their
own statuses. Fresh download, exact member bytes/modes/digests, catalog restore
and optimized saved inspection exit 0; the saved reader executes no target.
[Compact retention summary](../../../../docs/research/results/stdlib-words-linux.json).

```sh
python3 scripts/artifacts.py restore stdlib-words-linux --from release
python3 -O .research-cache/evidence/pattern-in-scope/stdlib-words-linux-20261113/review_saved.py \
  .research-cache/evidence/pattern-in-scope/stdlib-words-linux-20261113
```

Reviewed under existing S-ITER-003/S-MODULE-011 and Core span/word/outcome contracts
in paired D154/C165. There is no compiler special case, grammar, Core source,
operation, ABI or review-lock change. No generic callback, owning traversal,
sortedness proof, runtime performance, smaller binary or whole-agent token gain
follows from this packaging. Dependency source still counts in fair cost studies.
