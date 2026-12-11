# Words, without the wrapper

A word span contains unsigned words. A read checks the selected value or
length against the domain at its destination.

```vive
module pick;
pub domain Index=0..18446744073709551615;
pub domain Value=0..255;
pub run(view input:Words,index:Index)->Value {
  return input[index];
}
```

`Value` in the return contract supplies the checks in `Value(input[index])`.
On `[7,256]`, index 0 returns 7 and index 1 traps. An absent position
also traps. Other elements are never scanned. Use a full unsigned domain
to accept every word. A local can get its domain from a later use. If
none determines it, write `n:Index := input.len;`. [Checked reads](../../../../spec/SPEC.md#s-library-018)

Helpers may read their incoming roots, including checked children received
through existing window calls. Coordinates are relative to the helper's span;
existing frames release children before parent reuse, including on traps.
Core uses existing `span.load`/`span.len`; no provider declaration or new ABI is
needed for these pure reads. Existing provider operations keep their own outcomes.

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
