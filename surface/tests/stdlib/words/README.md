# Readonly word traversal

[std.words](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/std/words.vive) contains ordinary checked Source helpers:

| Function | Result | Empty input |
| --- | --- | --- |
| `total(view input)` | Exact unsigned sum; overflow traps | `0` |
| `count(view input,key)` | Number of values equal to key | `0` |
| `find(view input,key)` | First `Found(Index)` or successful `Missing` | `Missing` |

Input need not be sorted. Indices are relative to the selected view; underlying
memory and caller roots remain readonly. Domain signatures and Match keep their
canonical defining-module identity across repeated imports. Invalid windows
trap; successful missing and trap remain distinct. Output sentinels and full
backing/canaries are checked, not just the visible scalar result.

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

```sh
python3 -m unittest surface.tests.component.test_std_words -v
python3 surface/tests/stdlib/words/check.py /tmp/vive-words --lake /absolute/path/to/lake
```

The runner stages the actual ordinary module beside the frozen client and saves
CLI/API/emission, Core admission, Reference and native receipts. Directly running
the frozen client in its fixture directory requires staging its std dependency;
there is no implicit package resolver. It guards captured source, HEAD and Core
tool identities. This qualification uses fixture HEAD plus captured working
sources and prebuilt Core tools, not a clean implementation commit or fresh Core
build. The immutable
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
