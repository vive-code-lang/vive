# Retained mutable-byte module evidence

The [private evidence release](https://github.com/vive-code-lang/vive/releases/tag/evidence-2026-11-05)
holds `mutable-byte-module-effects-20261113.tar.gz`: 216 files, 1,288,137 logical
bytes (217,331 compressed). Fresh download and normal restore matched every
member byte, mode and digest; optimized saved inspection passes. The packet includes selected
new client receipts, the explicitly reused baseline report, original input
contracts, first failures and separate normal-tool histories.

```sh
python3 scripts/artifacts.py restore mutable-byte-module-effects --from release
root=.research-cache/evidence/pattern-in-scope/mutable-byte-module-effects-20261113
python3 -O "$root/review_saved.py" "$root"
```

New client execution holds `9b70a6027` plus the retained three-file compiler patch:
24 Reference / 48 native behavior observations plus four separate empty-buffer
checks. It is not clean-commit provenance. The twelve manual effects and native
empty case are exact prior reuses; the earlier Core baseline is copied as a
receipt, not re-executed or added to these totals. Captured tool identities match.
All 28 new native outputs were retired: 474,672 summed logical bytes.

Four normal-tool histories / 14 CLI calls at `24a31f2b7` pass six canonical APIs,
qualified context, an actual imported Source body edit, fresh client dependency
revision with unchanged API, and stale-root-edit refusal. No post-edit runtime is
claimed. The deliberate declaration-host refresh and compiled query route remain
separate from the captured runtime tools; no zero-host-build claim follows.

**Source-test erratum:** the original eight-method pass summary was false. The
immutable packet already retains failed reviewed Source logs; they are not
passing Source evidence. A new corrected original-scope replay against exact
`24a31f2b7` passes normal/-O separately. Read the [erratum](ERRATUM.md) before
using this packet; runtime/tool and restored-byte checks remain valid.

Preimplementation failure and the post-patch None-versus-False test assertion
remain retained. The latter corrected a forecast of an unchanged helper return,
not the language, compiler, input fixture, API or behavior oracle. Source-only
readonly variants are not runtime cases. No executable, unrelated cache tree,
private configuration or credentials are included. Saved inspection executes no
targets and adds no native theorem, general lifetime, speed/size or agent-cost win.
