# Migrate a Vive program from draft 490

Check the affected headers and expressions before rebuilding. A program can
still compile after an output changes name or a shift changes direction.
For earlier releases, review the [edition changes](spec/CHANGES.md).

[Source changes](#source-changes-to-check) ·
[Commands and dependencies](#update-commands-and-dependencies) ·
[Optional syntax](#optional-shorter-forms)

## Source changes to check

### Preserve named procedure results

Check logical `fn` and `signature` headers with **one bare name after `->`**.
A built-in type or capitalized name now denotes an unnamed result of that type,
unless the name already denotes an input, a vacant parameter or a place with
a named default. A compound type such as `&Row@src` also denotes one unnamed
result. Lists of success results and explicit `name:T` annotations keep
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

### Check shared types after `!`

With `places: word`, `! tag code:u8` used to give a fresh `tag` type
`word`. Both fresh places now have type `u8`. For `tag = 255` and
`code = 2`, `tag +% code` changes from 257 to 1. To preserve the
old types, write `! tag:word, code:u8` or `! tag, code:u8`.
A place already declared by name keeps its type. In
`-> count:word ! count tag code:u8`, `count` is a word on both exits.
Use `! count tag, code:u8` to keep `tag` a word too.

### Keep nominal types when adopting built-in names

Braced value modules accept `word`, `bool`, the signed and unsigned
integer widths, `view src:bytes`, `edit dst:bytes` and `view data:words`.
`Word`, `Bool`, `Bytes` and `Words` also work. The intrinsic
`word` and `u64` have equal bounds but are distinct types.

Keep existing public domains. Even `domain Word = word;` declares a
distinct type. A declared type shadows its exact spelling. With
`domain Word = 0..7;`, `Word(n)` checks 0–7 while `word(n)` uses the
full unsigned range. A local helper named `u8` takes precedence over
the built-in conversion.

An inferred read can use the domain of a later result. Keep a narrower
check such as `Wide(Digit(input[i]))` if every item must fit `Digit`.
The shorter `Wide(input[i])` checks only `Wide`.

If `Octet` is a named unsigned domain with bounds 0–255, `~x` still
flips 64 bits before checking those bounds. To flip eight bits of an
`x:Octet`, use `Octet(~u8(x))`. The built-in `u8` and the nominal
`Octet` have equal bounds but different complement widths.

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

The same ambiguity occurs in a braced `proc`. End the label at
`retry:` and start `x := n + 1;` on the next line.

### Check names in braced variant cases

`Shift(first last:word)` declares two payload fields. Draft 490 joined
those names into `firstlast`. If the case should keep its single field,
write `Shift(firstlast:word)`. A comma separates groups and anonymous
fields. `Shift(first last:word, word)` has three fields.

### Check grouped names in braced Core procedures

`proc f(a b:word, out?:word) ok(=,out) err(=) { ... }` now takes two live
words. Draft 490 could join `a b` into one name `ab`. For one input spell
`ab:word`. Separate groups with commas in braced modules.

### Give conflicting imports distinct names

Inside a package, `import low as m` followed by `import high as m`
could silently redirect `m.read()?` to another module. A file and
a package module could also share an alias. These conflicts now
produce `S_IMPORT`. Remove an unused import or rename the two aliases
and call the intended module.

```vive
import low as a
import high as b
fn get(): word = b.read()?
```

### Disambiguate dependency paths

Local declarations take precedence. Among dependencies, `import alpha.x`
selects module `x` of package `alpha` even if package `beta` has a
module named `alpha.x`. Select the latter with `import beta.alpha.x as other`.

If two transitive dependencies export `provider.m`, the last loaded
version could win in draft 490. An ambiguous import now reports both
origins. Use one provider version or rename the colliding module.
For a dotted package or module name, the diagnostic can suggest
an unambiguous shorter path. An alias after `as` renames the import
after resolution and cannot select a provider.

### Check qualified column reads

`Shape::Red.count` reads the `count` column declared by `codes Shape`.
Draft 490 could read a local array called `Shape_count` instead. If you
intend to index that local array, write `Shape_count[Shape::Red]`.

### Keep unsigned bit patterns explicit

Without a typed destination or peer, a logical expression such as
`delta := -2` now infers `i64`. The test `-1 < 0` is true even in
wrapping arithmetic. When two integer literals share that signed type,
both must fit `i64`. If an old wrapping program used `-1` as an
unsigned mask, write `word.max`. For an unsigned local, declare
the type of its destination.

### Keep declarations outside code lists

Inside a code list, the row `codes Width` names two members. Draft 490
could also treat it as a second family. If you used `Width.len`, check
which family you meant and declare it outside the list.

An indented `import Peer as Alias` under `codes Tags =` likewise names
four members. If you relied on it to load `Peer.vive`, add a separate
`import Peer.vive` at the left margin.

### Distinguish nested static loop variables

In `static for n in [i]`, an inner `static for n in ..2` now
binds `n` to 0 and 1. Draft 490 could bind `i` instead. If the inner
body used `i` for that index, name the inner variable `j` and use
`j` for the index. An enclosing binding is visible again after the loop.

A named table cell `value` now sees a surrounding `static let value = 3`.
If the cell should read the runtime input `value`, write
`static let {value} = 3` and use `{value}` wherever you intend
the constant.

### Choose a static loop’s record or code family

With `types Lane: *` and `types Signal: *`, both prefixes might
expose `Phase`. Draft 490 could silently iterate a record instead of
a code family. If `static for item in Phase` is ambiguous, specify
`LanePhase` or add `types Lane: Phase` to select that name.

### Review masked shifts in value functions

`x <<% k` shifts left. Draft 490 could shift right instead. For
`x = 16` and `k = 65` the result changes from 8 to 32. If you want 8,
use `x >>% k`. Both operators use the low six bits of the count.

The data operand must cover the full unsigned 64-bit range. If `Word`
has that range and `Small` is narrower, widen before shifting.
`Small(Word(x) <<% k)` checks the narrowed result. Keep `<<` or `>>`
to reject counts outside 0–63.

Narrow built-ins also check the count against the operand width.
For `b:u8`, `b >> 8` traps. `word(b) >> 8` yields zero. A declared
integer interval uses a 64-bit carrier.

In `x >> (k & 63)`, the masked value must fit the domain of `k`.
For `domain Step = 64..127;` and `k:Step`, draft 490 could skip
that check. The expression now traps. For full-width unsigned `x`,
use `x >>% k`. To keep a checked shift, widen first with
`x >> (Word(k) & 63)`.

<!-- vive:run -->
```sh
d=$(mktemp -d)
cat > "$d/shifts.vive" <<'VIVE'
module shifts;
pub domain Bits = word;
pub left(x k:Bits) -> Bits => x <<% k;
VIVE
./vive run "$d/shifts.vive" --entry left --inputs 16 65
```

```json
{"status":"ok","value":32}
```

## Update commands and dependencies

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

### Pass views and read multiple results

`./vive run FILE NAME` accepts `hex:0123` for a byte view and `span:10,20`
for a read-only word span. Pass live inputs in declaration order.
For Boolean inputs use `true` or `false`. Boolean procedure results
are 1 or 0, just as in C. One result keeps its scalar format. Zero or several results form an
array. On refusal `result` is null. Earlier byte edits are still visible
in `mutableBytes`. See [worked calls](../core/bench/host-results/README.md#compare-success-refusal-and-fault).

For a procedure with `f32` or `f64` inputs, pass a decimal such
as `1.5` or an exact bit pattern such as `bits:0x3fc00000` for
`f32`. Floating results are unsigned IEEE bit patterns. Use
`-0.0` for negative zero, or `"-0.0"` inside a JSON array.
Your existing wrappers that pass and return integer bits still work.
An ordered `--inputs -` now rejects a missing number. Pass `0`
if the old call relied on that value.

### Read the status and the value

For a braced value function, use `--entry NAME --inputs VALUE...`
to preserve Surface types. For example, this form passes `false`
and reads a JSON Boolean. The positional form sees the lowered
Core frame, which can represent the same input as the word 0.

In files mixing value functions and procedures, `--entry` now follows
the selected declaration. For a value function, read `value` and
handle `trap` with exit 1. A script that needs the original Core
frame and `result` can use the positional call.

A typed call can return a record or a tagged value. A returned `Err`
is a value on a successful call. A trap exits 1 without a value.
For edited byte inputs, inspect `mutableBytes` even after a trap.

### Use bundled value modules

An import such as `import std.search as s;` now finds the installed module
and its Core provider. A local `std/search.vive` still wins. To use the
installed version, remove an unmodified local copy and its redundant
`--core-library` flag. An explicit provider replaces the entire inferred
selection. Keep customized modules and providers together.

For a project with a public value function, use
`./vive surface run PROJECT --entry module.name --inputs VALUE...`
to pass typed values and read `value`. Existing `./vive run PROJECT`
commands keep the package result format.

For a value entry use `./vive signature std.search --entry lower`.
For the physical provider use `./vive signature std/search.vive --entry lower_bound`.
Their types, access modes and callable names differ.

### Review stored method fingerprints

Run `./vive api FILE` before refreshing a stored fingerprint. The
entry slots and both exits of public physical methods now contribute
to the fingerprint even when the source and layout are unchanged.

A signature query now shows type spellings usable from the caller.
For example, after `import units as u;`, the same type can appear as
`u.Volume` instead of `units.Volume`. Compare the declaring module
and the type before treating a changed name as a changed interface.

If a script reads a generic method binding in `./vive package interface DIR`,
read `binding.call.name` and `binding.call.types`. These fields replace
`binding.method` and `binding.types`.

### Rebuild compiled package dependencies

A draft 490 `.vpkg` with physical slots lacks the per-slot modes required
by the package reader. Repack it from source with the new compiler,
for example `./vive package pack codec -o codec.vpkg`. Keep your original
`--body NAME` options for procedures a consumer runs under Reference.
Rebuild dependencies before their consumers. This change needs no source
edits and preserves the external C ABI. See [package builds](../core/design/packages.md).

If you have only the old archive, obtain a rebuilt `.vpkg` from its
publisher or keep using the compiler that matches the archive. Generating
a new consumer alone cannot restore the missing slot descriptions.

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
| Group case fields | `Shift first:word last:word` | `Shift first last:word` |
| Compute a static integer | `static let mask = 1 << n` | `static mask := 1 << n` |
| Load two files | `import bounds.vive` and `import std/ascii.vive` | `imports bounds std/ascii` |
| Bind a local function | `let add = fn(x:word) ...` | `add := fn(x:word) ...` |
| Declare a full-width code column | `cost:u64` | `cost:word` |
| Read a code column | `Op_cost[i]` | `Op.cost[i]` unless a local shadows `Op` |
| Build a fixed array | `let v:u8[2] = .(3 7)` | `v:u8[2] := [3 7]` |
| Infer a fixed word array | `let v:word[3] = .(3 5 7)` | `v := [3 5 7]` |
| Bind a variant’s declared fields | `Shift(first, last) => ...` | `Shift(..) => ...` |
| Update a value field | `row.total = row.total - (a + b);` | `row.total -= a + b;` |
| Group value parameters | `f(x:N, y:N)` | `f(x y:N)`. Calls still use commas. |
| Group value fields | `record Pair { low:N; high:N; }` | `record Pair { low high:N; }` |
| Infer a private value helper | `square(n:Count) -> Total { ... }` | `square(n) { ... }` when its uses fix both types |
| Return a value | `pub twice(x:N) -> N { return x+x; }` | `pub twice(x:N) -> N => x+x;` |
| Declare a nominal domain | `domain Word = 0..18446744073709551615;` | `domain Word = word;` |
| Type each Core slot | `proc f in x:word y:word out?:word` | `proc f(x y out?:word)` |
| Declare scratch slots | `locals i:word j:word` | `locals i j:word` |

Retain both `ok` and `err` clauses on a physical header. In parentheses
a type and `val` apply to the whole group, but `?` applies to one slot.
**`in x y:word` leaves x vacant. `(x y:word)` makes both inputs live.**
Keep `in` for entries with untyped slots, frame references or grants.

A plain `fn` stays public in an indented file. You can also write
`pub fn`. Braced modules still require `pub` on exported names.

In a parenthesized or braced physical header, `read x y:word`
requires both scalars to stay read-only. If a slot itself is called
`read` or `val`, give it a type such as `read:word`.

`imports channel` loads a file. Keep `import channel` for the protocol.
Keep singular `import` for a module alias.

Quote a file path containing spaces, parentheses or a comment marker,
for example `imports helper "my files/rows.vive"`.

A logical procedure can `return src[..cut], src[cut..]` to lend two
windows. On implicit refusal, the return releases any earlier loans it
opened unless the refusal exit retains them. Explicit handlers and
earlier assignments still need their own cleanup.

Use `fma(a, b, c)` when you want the product and sum rounded once.
Keep `a * b + c` when separate roundings matter. In a floating context
`static(7 / 2)` gives 3.5. In `f32(7 / 2)` the integer division gives 3
before the conversion.

For `-> kind:word, width flags:word=0`, `return 7 32` gives
`7,32,0`. You can still omit the whole defaulted group. A bare `return`
publishes places already filled.

For a logical call, name later inputs in declaration order. Omitted
inputs use their declared defaults. Keep `..` when you intend to forward
names from the caller. Here the default fee is 7 and the local fee is 9.

<!-- vive:run -->
```sh
d=$(mktemp -d)
cat > "$d/price.vive" <<'VIVE'
private fn price(seed:word, fee:word=7, scale:word=2) -> word = seed + fee * scale

fn quotes(seed fee:word) -> standard custom:word
  a := price(seed, scale: 5)?
  b := price(seed, .., scale: 5)?
  return a, b
VIVE
./vive run "$d/price.vive" --entry quotes --inputs 3 9
```

```json
{"status":"ok","result":[38,48],"value":[38,48]}
```

A positional physical call still supplies every place in order. For
a frame call with named destinations, skipped live inputs use
declared defaults. Use `..` to prefer matching locals. Given `fn read(x:word) -> value:word ! code:word`,
use `if try read(x, value: n, code: why)` to bind `n` on success and
`why` on refusal.

In a value module, `sum Choice { Empty, Item(N) }` still declares a type.
You can use `sum` as a function, local or field name.

In a concrete logical body, `expand Clamp(dst, n, limit)` can be
`Clamp(dst, n, limit)` on its own line. Use `Name()` for a fragment without
arguments. Omit `?` because the inserted statements use the caller’s refusal
path. Keep `expand` in reusable templates and for computed or shared names.
A procedure of the same name takes precedence over a fragment.

For more examples, see [Writing Vive](agent-guide.md) and the
[Surface syntax guide](../surface/SYNTAX.md).
