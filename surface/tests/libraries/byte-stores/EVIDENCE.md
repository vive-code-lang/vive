# Retained Linux direct byte-store evidence

The immutable [private release](https://github.com/vive-code-lang/vive/releases/tag/evidence-2026-11-05)
contains `byte-stores-linux-20261113.tar.gz`: 287 files, 1,712,609 uncompressed
bytes and 352,740 compressed bytes. SHA256:
`172d11fd813bea4987340eeb4277c97cdfce983aa2b702ed4ec524e22ee59299`.

```sh
python3 scripts/artifacts.py restore byte-stores-linux --from release
python3 -O .research-cache/evidence/pattern-in-scope/byte-stores-linux-20261113/review_saved.py \
  .research-cache/evidence/pattern-in-scope/byte-stores-linux-20261113
```

Upload, fresh download, exact archive/member bytes/modes/digests, standard
catalog restore and optimized saved inspection exit 0. The small saved reader
checks all expected observations and command exits, frozen inputs, 18 saved
normal CLI products and cleanup. It invokes no target. No new campaign,
corruption experiment or benchmark was added.

The [contract](CONTRACT.md), [26 manual histories](CASES.json) and
[Source](source.vive) remain byte-identical to `dccf0f988`. Each runtime captures
53 input identities. Complete compiler snapshots match implementation
`5266a965c`; recovery is `6cd328ea0`. Actual producing provenance is
`dccf0f988` plus captured local compiler/receiver files, not a clean-commit run.
Prebuilt Core/GCC/Lean tool identities and the working compiler patch are
retained. Generated C, GCC and OS execution keep their trust boundaries.

The first process exits 1 after three CLI commands and zero Reference/native
observations: `edit inspect --context` rejected with command exit 2 because
no provider library was selected. Only that unnecessary context request changed
to ordinary body inspection. Compiler, Source and numerical answers remained
unchanged; both attempt records and the original failure are retained.

The corrected process exits 0 with 147 successful commands, 52 Reference /
104 native observations and 18 normal CLI emissions. These reuse the same 26
original histories across inline/shared and GCC O0/O3, without adding independent
answers. Every product receives actual Core admission and Reference/native
execution. Complete returned values, final bytes, effect order, half-open
windows, canaries and unpublished trap outputs match frozen expectations.
API and normal CLI products agree with the captured compiler products.

Twenty-five Source methods pass both normally and under optimized Python; six
are new and nineteen cover existing byte/word/group behavior. Normal/-O, smoke
and spec write/final-write/check logs have actual exit-0 sidecars. All 18 smoke
products match the corresponding actual runtime CLI products byte for byte.
The independent Darwin qualification and its four informed controls remain
separate in `byte-stores-darwin`; they are not part of these 26 histories.

All 36 owned executables were retired: 563,376 logical / 589,824 allocated bytes.
No Rust output was created. Shared active Core Lean tools/cache remain retained;
no executable, build cache or private configuration is archived. No Core source,
ABI, review-lock refresh or rebuild was required. General mutable traversal,
rollback, native refinement, performance, application parity and the minimum
whole-agent 2x gate remain outside this finite evidence.
[Compact Linux summary](results/linux-summary.json).
