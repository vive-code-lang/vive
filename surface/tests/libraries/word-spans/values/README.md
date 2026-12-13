# Read a word from a span

On `[7,256]` a read of index 0 returns 7. Index 1 fails the conversion to u8. Index 2 fails the bounds check. Other elements remain unread. See [the client](index.vive).

```vive
pub fn small(xs:span, i:word):u8 => u8(xs[i])
```

Run `python3 -m unittest surface.tests.component.test_word_values` from the repository root. It replays the [recorded cases](CASES.json) through the current compiler. See [word spans](../README.md) for the host call.

## Original qualification

The following results and restrictions apply to the revisions named in the study.

The [contract](CONTRACT.md), [24 manual histories](CASES.json) and
[Source](source.vive) were frozen at `40aad2282` before compiler changes.
At `91cedb13b` plus the captured compiler patch, the full flow passes48 Reference
and96 native observations across inline/shared requests and GCC O0/O3. Windows
use the same actual checked shared frames for both requests. Seven focused
Source methods pass normal/optimized Python;56 adjacent and81 unit methods pass
normally. All48 temporary executables were retired:754,112 logical bytes.

The initial receiver expected a numeric release count where Core returns a
release list. Correcting that schema left every original scalar answer and all
compiler/Source bytes unchanged. The first Source test harness also had a
missing record-field semicolon and an incorrect legacy refusal priority; the
first adjacent command named a nonexistent test module. Preserve those failures
separately from the completed corrected runs. The initial paired-spec generation
also stopped at the expected checkpoint-edition mismatch during handoff.

```sh
python3 -m unittest surface.tests.component.test_word_values
python3 surface/tests/libraries/word-spans/values/runtime.py /tmp/vive-word-values \
  --head "$(git rev-parse HEAD)"
```

The runtime uses captured prebuilt Core tools and the repository's Core Lean
toolchain. Its guard requires unchanged compiler/input/tool identities and HEAD.
The separate normal-tool flow at `d8f639daf` plus its captured producer passes
15 commands, including stale/invalid edit refusals and one informed edited
Reference/native O3 observation. The exact edited file returns4 instead of8;
its API is unchanged. No provider/declaration-host build is needed. Its owned
executable is retired. Raw reports remain separate from maintained expectations;
retention has its own checkpoint. These finite checks
establish no performance, full deployment, native-proof or whole-agent2× result.
