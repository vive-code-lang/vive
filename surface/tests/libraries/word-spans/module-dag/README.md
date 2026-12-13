# Share a word reader between modules

Both modules expose the same leaf reader and use the same domains. Editing the reader affects both calls. A private declaration cannot be re-exported. See [the client](imports/client.vive).

```vive
pub fn total(xs:span, a b:Index):Value
  child := xs[a..b]?
  return left.pick(child, 0)? + right.pick(child, 1)?
```

Run `python3 -m unittest surface.tests.component.test_word_module_dag` from the repository root. It replays the [recorded cases](CASES.json) through the current compiler. See [word spans](../README.md) for the host call.

## Original qualification

The following results and restrictions apply to the revisions named in the study.

The [contract](CONTRACT.md), [fourteen manual histories](CASES.json) and five
Source modules were frozen at `e69ef6263` before admission changes. The actual
old frontend refuses S_VIEW at its two-module limit. An earlier pre-freeze
reserved function name caused S_SYNTAX; renaming it before the freeze changed
no arithmetic answer. Source refusal tests initially used a forwarding form
without parentheses; correcting only that actor reaches the intended S_VIEW.
Both original receipts remain separate.

**42 focused methods pass normally and under optimized Python; 81 units pass.**
They include the new Source/actual Linked checks plus delivered Bytes DAG,
provider-window and Words alias gates. Shared target aliases, complete partitions,
private domains, scalar-only public roots, view-only access, unused mixed
carriers/prototypes/records, cycles and actual module/reconstructed depth budgets
are checked. The structural graph validator is shared; carrier authority remains
separate. Cached approval flags grant no admission.

The first actual runtime exits 0/report passes: **75 successful commands,
28 Reference / 56 native observations** across both normal export modes and
GCC O0/O3. Ordinary check/API/context/body inspection, eight normal exports and
real Core admission pass. Native consumers check unchanged complete backing and
trap-output sentinels. Cases include maximal words, arithmetic overflow, nested
relative windows, invalid/empty ranges, domain traps and parent reuse. All
sixteen owned executables were retired: **252,288 logical / 262,144 allocated
bytes**. No Rust output; active shared Core/tools remain retained.

Producing base `622f88684` plus captured compiler/test files and prebuilt tool
identities is not clean-commit or fresh-Core qualification. Paired D151/C162
reviews the existing Core frames/ABI with no Core source or lock change. Initial
spec generation stopped at the old checkpoint-edition metadata; aligning the
checkpoint restores generation/check without weakening validation.

```sh
python3 surface/tests/libraries/word-spans/module-dag/runtime.py /tmp/vive-word-dag \
  --head "$(git rev-parse HEAD)"
```

Use unused output and stable HEAD/compiler/inputs/tools. The immutable
[private release](https://github.com/vive-code-lang/vive/releases/tag/evidence-2026-11-05)
retains `source-word-module-dag-linux-20261113.tar.gz`: 165 files / 928,110 bytes
(187,753 compressed), SHA256
`d7b30a0a33c709fc73a53e7f9796e9bdde3e9bc66a960f2e132dc6f9e9210d02`.
All 49 compiler and eight fixture identities match feature `59a6485a9`; the
copied Reference harness also matches its committed bytes. Frozen inputs remain
exact. Original Source/spec failures, full outputs and cleanup receipts survive.
Fresh download, exact member bytes/modes/digests, catalog restore and optimized
saved inspection exit 0; the saved reader executes no target.
[Compact retention summary](../../../../../docs/research/results/source-word-module-dag-linux.json).

```sh
python3 scripts/artifacts.py restore source-word-module-dag-linux --from release
python3 -O .research-cache/evidence/pattern-in-scope/source-word-module-dag-linux-20261113/review_saved.py \
  .research-cache/evidence/pattern-in-scope/source-word-module-dag-linux-20261113
```

Public edit qualification, broader integration, native refinement, performance/deployment
and minimum whole-agent cost gates remain separate. Structural metadata checks
do not authenticate source omitted from invented Python objects.
