# Migrate a Vive program from draft 490

Check the affected headers and expressions before rebuilding. A program can
still compile after an output changes name or a shift changes direction.
For earlier releases, review the [edition changes](spec/CHANGES.md).

## Source changes to check

### Preserve named procedure results

Check logical `fn` and `signature` headers with **one bare name after `->`**.
A built-in type or capitalized name now denotes an unnamed result of that type,
unless the name already denotes an input, a vacant parameter or a place with
a named default. A compound type such as `&Row@src` also denotes one unnamed
result. Lists of results, explicit `name:T` annotations and `!` exits keep
their meaning.

| Intent under `places: word` | Draft 490 | Write now |
| --- | --- | --- |
| Keep a word count called `bytes` | `-> bytes` | `-> bytes:word` |
| Keep an output called `Plan` | `-> Plan` | `-> Plan:word` |
| Name a count `size` | `-> size` | `-> size` |
| Return one unnamed `Plan` | `-> :Plan` | `-> Plan` or `-> :Plan` |
| Force a lowercase type alias | `-> :count` | `-> :count` |

`fn count(n) -> word = n` can give the same answer even though its output
has lost the name `word`. Use `-> word:word` to retain the name, or `-> :T`
to force a type when `T` also names a place.
Check `success` and `failure` in `./vive signature FILE --entry NAME` before
relying on named arguments or forwarding. The [bit writer](../core/std/bit_packer.vive)
now says `-> bytes:word ! writer`. It returns a count on success and the
writer on refusal.

<!-- vive:run -->
```sh
./vive signature core/std/bit_packer.vive --entry bits_le_finish |
  python3 -c 'import json,sys
sig = json.load(sys.stdin)["signatures"][0]
for outcome in ("success", "failure"):
    print(outcome, [(p["name"], p["type"]) for p in sig[outcome]])'
```

```text
success [('bytes', 'word')]
failure [('writer', 'LEBitWriter')]
```

### Put a jump label on a separate line

In a logical procedure, `retry: x := n + 1` now declares a local named
`retry` of type `x`. To keep `retry` as a jump target, indent the next
statement at the same level.

```vive
fn next(n:word): word
  goto retry
  retry:
  x := n + 1
  return x
```

### Review masked shifts in value functions

`x <<% k` shifts left. Draft 490 could shift right instead. For
`x = 16` and `k = 65` the result changes from 8 to 32. If you want 8,
use `x >>% k`. Both operators use the low six bits of the count.

The data operand must cover the full unsigned 64-bit range. If `Word`
has that range and `Small` is narrower, widen before shifting.
`Small(Word(x) <<% k)` checks the narrowed result. Keep `<<` or `>>`
to reject counts outside 0–63.

## Keep the same driver and result format

From a checkout, run `./dev build`. The root `./vive` now handles standalone
Surface and Core files as well as packages. **If you used the Python arithmetic
control, insert `numeric` before `check`, `api`, `build` or `run`.**
Keep the source and the rest of the command. Package commands stay the same.

| Previous command | Command from the checkout root |
| --- | --- |
| `./vive run kernel.vive --input 10` | `./vive numeric run kernel.vive --input 10` |
| `./surface/vive check FILE` | `./vive surface check FILE` for the same JSON report |
| `core/.lake/build/bin/vive check FILE` | `./vive check FILE` for Core admission |
| `./surface/vive run FILE --entry f --inputs '[10]'` | `./vive run FILE --entry f --inputs 10` |
| `core/.lake/build/bin/vive run FILE f 10` | `./vive run FILE f 10` |
| `core/.lake/build/bin/vive coverage FILE f` | `./dev coverage FILE f` to build and run the proof tools |

Standalone `--inputs` accepts an ordered list like `--inputs 2 true` or the
original JSON array `--inputs '[2,true]'`. Use `-o` or `--output` for a build.

The two `run` forms report different outcomes for the same input. The
[sum example](../surface/spec/examples/sum.vive) accepts 0 through 20.
The typed call reports a trap and exits 1 for 21.

<!-- vive:run exit=1 -->
```sh
./vive run surface/spec/examples/sum.vive --entry sum_to --inputs 21
```

```json
{"status":"trap"}
```

The positional call exits 0. A script must read `status` to detect refusal.

<!-- vive:run -->
```sh
./vive run surface/spec/examples/sum.vive sum_to 21
```

```json
{"status":"err","result":null}
```

For input 10 the typed call returns `"value":55` and the positional call
returns `"result":55`. See [driver selection](../surface/BUILDING.md#choose-the-entry-point)
and the [numeric control](numeric-control.md) for build options.

### Read the status and the value

A typed call can return a record or a tagged value. A returned `Err`
is a value on a successful call. A trap exits 1 without a value.
For edited byte inputs, inspect `mutableBytes` even after a trap.

### Use bundled value modules

An import such as `import std.search as s;` now finds the installed module
and its Core provider. A local `std/search.vive` still wins. To use the
installed version, remove an unmodified local copy and its redundant
`--core-library` flag. An explicit provider replaces the entire inferred
selection. Keep customized modules and providers together.

### Ship the runtime headers together

Generated C and C++ declarations include the host layouts they need.
If your caller also uses worker helpers directly, include `vive_core.h`.
Ship `core/runtime/*.h` together or use [Python staging](../python/README.md).
See [runtime headers](../core/runtime/README.md#include-the-host-or-worker-header).

## Optional shorter forms

The following forms preserve the meaning of the examples on the left.

| Task | Existing form | Alternative |
| --- | --- | --- |
| Declare a fresh local | `let count:u32 = 3` | `count:u32 := 3` |
| Scope a fresh owner | `using row:T = acquire()?` | `using row:T := acquire()?` |
| Load two files | `import bounds.vive` and `import std/ascii.vive` | `imports bounds std/ascii` |
| Group value parameters | `f(x:N, y:N)` | `f(x y:N)`. Calls still use commas. |

`imports channel` loads a file. Keep `import channel` for the protocol.
Keep singular `import` for a module alias.

In a value module, `sum Choice { Empty, Item(N) }` still declares a type.
You can use `sum` as a function, local or field name.

In a concrete logical body, `expand Clamp(dst, n, limit)` can be
`Clamp(dst, n, limit)` on its own line. Use `Name()` for a fragment without
arguments. Omit `?` because the inserted statements use the caller’s refusal
path. Keep `expand` in reusable templates and for computed or shared names.
A procedure of the same name takes precedence over a fragment.

For more examples, see [Writing Vive](agent-guide.md) and the
[Surface syntax guide](../surface/SYNTAX.md).
