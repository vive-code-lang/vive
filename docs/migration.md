# Migrate a Vive program from draft 490

Before upgrading, save the procedure signatures your callers use with
`./surface/vive signature FILE --entry NAME` in the draft 490 checkout.
After upgrading, run `./vive signature FILE --entry NAME`.
Compare the names and types in `parameters`, `success` and `failure`.
A procedure can return the same numbers and still lose a result name.

If your build uses compiled packages, [repack the dependencies](#rebuild-compiled-package-dependencies)
first. For the arithmetic control, [update the command](#update-commands-and-dependencies).
Run `./vive check FILE` or `./vive test DIR`. Exercise both exits even
if the program still compiles.
For earlier releases, review the [edition changes](spec/CHANGES.md).

[Source changes](#source-changes-to-check) ·
[Commands and dependencies](#update-commands-and-dependencies) ·
[Optional syntax](#optional-shorter-forms)

| If your program uses | Review first |
| --- | --- |
| Named inputs and outputs | [Result names](#preserve-named-procedure-results), [refusal types](#check-shared-types-after-), [inputs named view](#name-an-input-called-view) |
| Integer arithmetic | [Casts](#choose-the-checked-integer-conversion), [inferred widths](#give-a-wider-local-its-intended-type), [masked shifts](#review-masked-shifts-in-value-functions) |
| Shared names | [Imports](#qualify-names-shared-by-typed-files), [method selection](#check-method-calls-with-explicit-type-arguments), [static bindings](#distinguish-nested-static-loop-variables) |
| Scripts and native callers | [Status and result](#read-the-status-and-the-value), [saved optimizer cases](#refresh-a-saved-optimizer-case), [C arguments](#regenerate-c-callers-of-emitted-core) |

## Source changes to check

### Preserve named procedure results

Check logical `fn` and `signature` headers with **one bare name after `->`**.
A built-in type or capitalized name now denotes an unnamed result of that type,
unless the name already denotes an input, a vacant parameter or a place with
a named default. A compound type such as `&Row@src` also denotes one unnamed
result. Lists of success results and explicit `name:T` annotations keep
their meaning.

A dotted exit such as `-> left.Item` returns that member of the
input group `left` when it exists. Write `-> :left.Item` to
select the imported type of the same name.

| Intent under `places: word` | Draft 490 | Write now |
| --- | --- | --- |
| Keep an output called `word` | `-> word` | `-> word:word` |
| Keep a word count called `bytes` | `-> bytes` | `-> bytes:word` |
| Keep an output called `Plan` | `-> Plan` | `-> Plan:word` |
| Name a count `size` | `-> size` | `-> size` |
| Return one unnamed `Plan` | `-> :Plan` | `-> Plan` or `-> :Plan` |
| Force a lowercase type alias | `-> :count` | `-> :count` |

For `fn count(n) -> word = n` under `places: word`, `success[0].name`
changes from `"word"` to `""`. Use `-> word:word` to preserve that
name for forwarding. Use the old result’s **actual type**. Under
`places: u16`, write `-> word:u16`. To force a type when `T` also
names a place, write `-> :T`.

With the old [bit writer](../core/std/bit_packer.vive)
header, the checker reports an unnamed `bytes` result at `return next` and
suggests `-> bytes:word`. Write `-> bytes:word ! writer` to return the count
on success and the writer on refusal. For a borrowed result, `-> bytes@src`
requires the returned bytes to come from the input `src`.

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

Check the success name and the refusal types independently. Under
`places: word`, change `-> word ! tag code:u8` to
`-> word:word ! tag:word, code:u8` to preserve both.

### Name an input called `view`

At the start of a logical `fn` or `signature` input group,
`view n:word` now names one read-only input. To keep two names,
write `view:word, n:word`. Ordinary inputs still default to read
access. Use `view n` to override an inherited edit.

Inside the procedure, `view row := group.rows[i]` borrows a host row.
For two destinations named `view` and `x`, write `view, x := pair()?`.
For two ordinary locals with the same initial value, write
`let view x:T = value`.

### Separate a destination named `edit` or `move`

After `let saved:word`, the call `invoke pair n edit saved ?`
can read `edit saved` as one argument if `edit` is a fresh name.
For two positional destinations, use `invoke pair(n, edit, saved)?`
or declare both names first. For labeled arguments, use commas even
if both names exist, as in `if try read(x:x, output:output, edit:edit)`.
The same rules apply to `move`.
To pass two owners, repeat the mode, as in
`if try choose move first move second key`.

### Keep nominal types when adopting built-in names

Braced value modules accept `word`, `bool`, the signed and unsigned
integer widths, `view src:bytes`, `edit dst:bytes` and `view data:words`.
`Word`, `Bool`, `Bytes` and `Words` also work. The intrinsic
`word` and `u64` have equal bounds but are distinct types.

Keep existing public domains. Even `domain Word = word;` declares a
distinct type. A domain shadows its exact spelling. With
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

### Type an ambiguous return

Suppose `Fresh` names both a function returning `N` and a tag
of `sum Choice { Fresh(N), Empty }`. Without a typed caller,
draft 490 could infer `N` for `relay(n:N) { return Fresh(n); }`.
The unresolved choice now reports `S_INFERENCE`. Even a tag in
a private sum in a linked module can cause this ambiguity.

Use `relay(n) -> N => Fresh(n);` to call the function.
Use `-> Choice` or `relay(n) => Choice.Fresh(n);` to construct
the tagged value. For a public sum imported under `r`, write
`r.Choice.Fresh(n)`. If `r` also exports a function named `Fresh`,
`r.Fresh(n)` selects it.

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
produce `S_IMPORT`. This includes implicit qualifiers. For example,
both `import disk` and `import "disk"` conflict with
`import tools as disk`. To keep `disk.value(1)?` bound to the file,
use `import tools` and call the other procedure as `tools.value(1)?`.
Drop unused imports. If you rename a qualifier, update its calls.

```vive
import low as a
import high as b
fn get(): word = b.read()?
```

### Qualify names shared by typed files

With `import alpha.vive` and `import beta.vive`, draft 490 could
pick the last module offering `value` and even bypass a private
local procedure. A local name now wins. If no local name matches
and both modules provide the procedure, the short call is ambiguous.
This also applies when one import is a typed module and the other
is a plain file.

Use `import alpha as a` and call `a.value(x)?` to select that
module. For a type shared by two imports, use `a.Cell` or define
`private type Cell = a.Cell`. A qualifier stays in the file
that declares it. In a package, a public procedure in **another
file of your own module** takes precedence over an open file import.
If both define `value`, check what `value(x)?` calls. To keep the
imported procedure, add `import disk as d` in the calling file and
write `d.value(x)?`. Use the same qualifier for `d.Cell(x)`.

An import alias must be one identifier. After `import util.steps as steps`,
call `steps.next(x)?`. Replace numeric or dotted aliases at each use.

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

### Check method calls with explicit type arguments

For a packet `p`, `p.score<Packet,word>()?` selects the same
method as `p.score()?` before applying the type arguments.
Draft 490 could call a free generic `score` instead of a
visible interface method. To keep that free call, write
`score<Packet,word>(&p)?` for a reference receiver.

### Check imported methods

After `impl lib.Read for Row`, `row.score()?` now finds the
imported method. To call a free function with the same name, use
`score(&row)?`. To select this method among several installed
bindings, use `lib.Read.score(&row)?`.

### Honor a method’s read access

If a Core method promises `read x:word`, repeat `read` on the
corresponding input of every installed procedure. Keep the input
unchanged on both exits. If the implementation needs scratch space,
copy the input to a local. Writing the input and restoring it still
requires edit access.

### Keep unsigned bit patterns explicit

Without a typed operand or destination, a logical expression such as
`delta := -2` now infers `i64`. The test `-1 < 0` is true even in
wrapping arithmetic. When two integer literals share that signed type,
both must fit `i64`. If an old wrapping program used `-1` as an
unsigned mask, write `word.max`. For an unsigned local, declare
the type of its destination.

### Choose the checked integer conversion

In `fn f(n:i16): i32 = word(n)?`, draft 490 could return −1 for
an input of −1, bypassing the unsigned range check. A word now
needs an explicit cast to a signed or narrower result. Use `= n`
to keep signed widening, or `= i32(word(n)?)?` to check both ranges.
For `fn f(n:u32): u16`, use `= u16(n)?` to check the narrower range.

`word(1)` explicitly requests a word, even in a wrapping expression.
For `v:u8` equal to 255, `word(1) +% v` now gives 256. Use
`1 +% v` to keep the eight-bit wrap and get zero.

In logical and physical expressions, a visible procedure named
`word` takes precedence over the built-in conversion. If `word`
is bound, use `Word(x)` when that spelling is free, or rename the
procedure. The same rule applies to a procedure named `Word`.

### Give a wider local its intended type

In `second(9, item)?`, the typed argument `item` gives the earlier
literal and the result type `u16`. For input 65534, adding 1 gives
65535. Draft 490 could then widen the inferred local `small` to
a word. Now it stays `u16` and its next addition wraps to zero.
Write `v:word := ...` or `let v:word = ...` to keep the old
result of 65536. The addition inside each initializer still uses
16 bits. For input 65535 both initializers wrap to zero.

<!-- vive:run -->
```sh
d=$(mktemp -d)
cat > "$d/widths.vive" <<'VIVE'
private fn second<T>(a b:T) -> value:T = b
fn compare(n:word) -> narrow wide:word
  item := u16(n)?
  small := second(9, item)? +% 1
  v:word := second(9, item)? +% 1
  return word(small +% 1), v +% 1
VIVE
./vive run "$d/widths.vive" compare 65534
```

```json
{"status":"ok","result":[0,65536]}
```

### Type a helper called with a shadowing local

In `private fn relay(n:word)`, a nested `let n:u8 = 7` or a loop index named `n`
hides the input. With `valid(n)?` inside that block, draft 490 could
infer `word` for the private helper from the hidden input. If the
checker reports `S_INFERENCE`, declare `private fn valid(value:word)`
to keep that width. After the block, `n` refers to the input again.

### Keep declarations outside code lists

Inside a code list, the row `codes Width` names two members. Draft 490
could also treat it as a second family. If you used `Width.len`, check
which family you meant and declare it outside the list.

An indented `import Peer as Alias` under `codes Tags =` likewise names
four members. If you relied on it to load `Peer.vive`, add a separate
`import Peer.vive` at the left margin.

### Publish shared catalogs

Add `pub` to code families and tables used by other files.
This also publishes their lookup and offset procedures.
Replace `private table` with `table`.

### Distinguish nested static loop variables

In `static for n in [i]`, an inner `static for n in ..2` now
binds `n` to 0 and 1. Draft 490 could bind `i` instead. If the inner
body used `i` for that index, name the inner variable `j` and use
`j` for the index. An enclosing binding is visible again after the loop.

Draft 491 replaced symbolic cells in a named table with static bindings
and template arguments at each use. A named table now supplies fixed
tokens. To keep the old substitution, write the rows where you select
them, for example `static for amount in [value, 4]`. A generated
table can also compute and store the cells in its defining scope.

After `static let {k} = 9` and `static let k = 3`, `return {k}`
now gives 9. Draft 490 could yield 3. Use `return k` to read the
bare binding and keep 3.

### Pass fragment outputs explicitly

Under `fragment Both dst src local ..`, every group in
`let a:word = src, saved:word = a +% 1` is private. Draft 490
could leave `saved` visible to the caller. Assign `dst = saved`
inside the fragment. After `expand Both out n`, read `out`.

### Choose a static loop’s record or code family

With `types Lane: *` and `types Signal: *`, both prefixes might
expose `Phase`. Draft 490 could silently iterate a record instead of
a code family. If `static for item in Phase` is ambiguous, specify
`LanePhase` or add `types Lane: Phase` to select that name.

### Review masked shifts in value functions

`x <<% k` shifts left. Draft 490 could shift right instead. For
`x = 16` and `k = 65` the result changes from 8 to 32. If you want 8,
use `x >>% k`. For a word, both operators use the low six bits of the count.

A named domain must cover the full unsigned 64-bit range. If `Word`
has that range and `Small` is narrower, widen before shifting.
`Small(Word(x) <<% k)` checks the narrowed result. Keep `<<` or `>>`
to reject counts outside 0–63.

Retest generic masked shifts even if a draft 490 archive loads. A saved
promise that accepts narrow intervals can make repacking fail with
`.numeric now needs`. Run `./vive package contract DIR` and check
which types callers use. If you accept the new requirement, add
`"fixedWidth":true` to that function’s `numeric` object in the
saved promise and repack.

Narrow built-ins also check the count against the operand width.
For `b:u8`, `b >> 8` traps. `word(b) >> 8` yields zero. A declared
integer interval uses a 64-bit carrier.

On built-in integers, `+%`, `-%`, `*%`, `<<%` and `>>%` wrap at
the data width. For `x:u8` equal to 255, `x +% 1` yields 0.
For `x:i8` equal to −128, `x >>% 9` yields −64.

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
| `./vive --version` for the arithmetic control | `./vive numeric --version` |
| `./surface/vive check FILE` | `./vive surface check FILE` for the Surface JSON report |
| `core/.lake/build/bin/vive check FILE` | `./vive check FILE` for Core admission |
| `./surface/vive run FILE --entry f --inputs '[10]'` | `./vive run FILE --entry f --inputs 10` |
| `core/.lake/build/bin/vive run FILE f 10` | `./vive run FILE f 10` |
| `core/.lake/build/bin/vive coverage FILE f` | `./dev coverage FILE f` to build and run the proof tools |

To save a new [verification report](numeric-control.md#check-a-frontend-change),
run `./vive verify > report.json` or
`python3 scripts/verify_domains.py > domains.json`. Both commands leave
the historical reports in `docs/vive/results/` unchanged.

With the installed compiler, use `vive lsp` or `vive holes FILE`.
In a checkout, run `./dev build viveLsp` before `./vive lsp` or
`./vive holes FILE`. The shortcut `./dev holes FILE` builds the server
and runs the query.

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
are 1 or 0, just as in C. One result keeps its scalar format. Zero
or several results form an array. On refusal `result` is null.
Earlier byte edits are still visible in `mutableBytes`.
See [worked calls](../core/bench/host-results/README.md#compare-success-refusal-and-fault).

You can name a procedure with borrowed inputs or a floating result
`main`. A closed service `main` still reports `rows`. For example,
`fn main() -> a b:word = 1, 2` reports two rows.
`fn main(n:word) -> a b:word = n, n` called with 2 reports
`"result":[2,2]`.

For a procedure with `f32` or `f64` inputs, pass a decimal such
as `1.5` or an exact bit pattern such as `bits:0x3fc00000` for
`f32`. Floating results are unsigned IEEE bit patterns. Use
`-0.0` for negative zero, or `"-0.0"` inside a JSON array.
Your existing wrappers that pass and return integer bits still work.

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

If Core rejects a frame during `./vive surface check`, the command
exits 2 with status `rejected`. Read `diagnostic.message`. Expect
`S_CORE_REJECTED` in `diagnostic.code` and `core-admission` in
`diagnostic.phase`.
In `request` or `serve`, look inside `error`. Keep handling I/O
or tool failures as `tool-error` on exit 3 with a top-level `message`.
The ordinary `./vive check` exit is unchanged.

### Use bundled value modules

An import such as `import std.search as s;` now finds the installed module
and its Core provider. A local `std/search.vive` still wins. To use the
installed version, remove an unmodified local copy and its redundant
`--core-library` flag. Keep customized modules and providers together.

An explicit selection replaces **all** bundled providers, including
those for value modules reached through other imports. List every
required provider. In Core or an indented module, write
`providers local/utf8 detail/rows`. Each file resolves its own imports.
If two paths reach the same value module, use the same provider files
in the same order or select them once in the common caller.

In `emit-core-exports` and `build-lib`, `--core-library std/utf8`
looks for `std/utf8.vive` in the current directory first, then the
installed Core file. Use `./std/utf8.vive` to require the local copy.
If generated Core still imports Surface modules, each module can infer
its providers from the same SDK. To use a different SDK, select the
providers explicitly when emitting Core. Keep the imported sources
and selected providers available at the emitted relative paths.
With `-o out/entry.vive`, imports are relative to `out`. If you
redirect stdout, the base is the current working directory.

For a value entry use `./vive signature std.search --entry lower`.
For the physical provider use `./vive signature std/search.vive --entry lower_bound`.
Their types, access modes and callable names differ.

In a Surface package, keep `import std.order;` and select
`std = { modules = ["std.order"] }` under `[dependencies]` in
`vive.toml`. The dotted name selects the value module. An undotted
dependency such as `"utf8"` selects the physical library.

### Register a typed project entry

For a typed project call, list the braced file under `surface` in a
named `[[module]]`. For example, save the [wire module](agent-guide.md#return-a-tagged-error-for-a-bad-read)
as `lib.vive` and add this to `vive.toml` after the package settings.

```toml
[[module]]
name = "wire"
surface = ["lib.vive"]
```

No separate interface file is required.
`./vive surface run PROJECT --entry wire.pair --inputs hex:1234 0`
reports `{"tag":"Ok","payload":[4660]}` in `value`.
Ordinary `./vive run PROJECT` commands keep the package result format.

### Refresh a saved optimizer case

Refresh an old `.vir` if replay reports “frame disagrees with its
linked declaration”, “unknown instruction template” or “template
source line differs”. For example, with `codes Kind = A=2 B=4 C=6 D=8`,
`nameof(Kind, i)` now computes the index from the fixed spacing
between tags. A draft 490 capture can have too many slots.

Keep the original. Run
`./dev opt refresh OLD.vir --out NEW.vir` to regenerate the frames
from the embedded sources. Reapply any intended block edits to
`NEW.vir`, run `./dev opt replay NEW.vir --json` and check that
the symptom still occurs.
See [Capture, edit and replay](../core/tools/optimizer.md#capture-edit-and-replay).

### Read wait reports

`./dev coverage FILE NAME --waits` can report a local cycle
in `firstUnsupported.reason`. If the worker cannot reach another
interaction, fork or return, inspect its own loop before looking
for a missing send or receive. A loop with a path to a return
can still pass this check.

### Review stored method fingerprints

Run `./vive api FILE` before refreshing a stored fingerprint. The
entry slots and both exits of public physical methods now contribute
to the fingerprint even when the source and layout are unchanged.

A signature query now shows type spellings usable from the caller.
For example, after `import units as u;`, the same type can appear as
`u.Volume` instead of `units.Volume`. Compare the declaring module
and the type before treating a changed name as a changed interface.

For grouped parameters, `frame` now uses the same paths as
`parameters`. For example, `./vive signature core/examples/page_log.vive --entry measure`
shows `previous.origin:word` in the frame. Update scripts that
expected generated names beginning with `vvarg_`.

When reading generic requirements from `./vive package interface DIR`, use
`binding.call.name` in place of `binding.method` and `binding.call.types`
in place of `binding.types`.

In `./vive package interface DIR`, procedure records no longer store `logicalCall.edits`.
Physical slots in `args` carry their bindings, but their names can
be numbers. To get the source names, run
`./vive package signature DIR --entry NAME` and select the
`parameters` with `mode` equal to `edit`.

For saved `./vive package contract DIR` promises, keep
`binding.method` and `binding.types` in `requires`. Logical
procedures still report `frame.logical.edits`.

### Regenerate C callers of emitted Core

If you export C from the output of `emit-core-export`, regenerate
the Core file, C worker and header together. Draft 490 could lose
an `edit` when printing the Core header. The new header preserves
the edit, groups the read-only words and retains the object on
both exits.

<!-- vive:run -->
```sh
d=$(mktemp -d)
cat > "$d/update.vive" <<'VIVE'
struct State count:word
fn update(edit state:State, x y:word)
  state.count += x + y
VIVE
./vive emit-core-export "$d/update.vive" --entry update -o "$d/frame.vive"
grep '^proc update' "$d/frame.vive"
```

```text
proc update(edit state:State read x y:word) ok = err =
```

For this worker, change `vive_update(s, 2, 3)` to
`vive_update(&s, 2, 3)` and rebuild the caller. An initial
count of 9 becomes 14. The old worker built through emitted
Core left the caller’s count at 9. Direct C export from the
logical source already took a pointer.

### Rebuild compiled package dependencies

A draft 490 `.vpkg` with physical slots lacks the per-slot modes required
by the package reader. Repack it from source with the new compiler,
for example `./vive package pack codec -o codec.vpkg`. Keep your original
`--body NAME` options for procedures a consumer runs under Reference.
Rebuild dependencies before their consumers. Storing the modes requires no source
edits. If you export C through generated Core, [review the caller](#regenerate-c-callers-of-emitted-core). See [package builds](../core/design/packages.md).

If you have only the old archive, obtain a rebuilt `.vpkg` from its
publisher or keep using the compiler that matches the archive. Generating
a new consumer alone cannot restore the missing slot descriptions.

### Avoid runtime symbols in C

Regenerate C with the matching [frame runtime](../core/runtime/runtime.h).
If your C code calls that runtime directly, replace its `vive_` prefix with
`vv_rt_`, as in `vv_rt_init(rows, count)`. Keep your public `vive_` exports.
Rename a raw provider that uses `vv_rt_` and update its binding.

For a plugin table named `vive_scale`, rename any provider called
`vive_scale_type`, `VV_PLUGIN_vive_scale` or `VV_HOST_TYPES`.
See [generated plugin headers](../core/tests/integration/open_interface/README.md#inspect-the-generated-headers)
for the other names the table reserves.

### Ship the runtime headers together

Generated C and C++ declarations include the host layouts they need.
If your caller also uses worker helpers directly, include `vive_core.h`.
Ship `core/runtime/*.h` together or use [Python staging](../python/README.md).
See [runtime headers](../core/runtime/README.md#include-the-host-or-worker-header).

## Optional shorter forms

Keep the spelling on the left when it expresses your intent.

### Indented procedures and templates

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
| Read a literal window | `text := "é.\0"` then `return text[first..].len` | `return "é.\0"[first..].len` |
| Borrow byte views | `rows:bytes[] := ["OK", payload]` | `rows := ["OK", payload]` for `payload:bytes` |
| Bind a variant’s declared fields | `Shift(first, last) => ...` | `Shift(..) => ...` |
| Construct a variant | `let a:Action = Keep()` | `a := Action.Keep()` |
| Read a returned integer reference into a word result | `r := right_of(&p)?` then `return r` | `return right_of(&p)?` |

For a static code mask, `static bits := maskof(Role Busy Ready)`
replaces `static let bits = Role::Busy.mask | Role::Ready.mask`.

A plain `fn` stays public in an indented file. You can also write
`pub fn`. Braced modules still require `pub` on exported names.

`imports channel` loads a file. Keep `import channel` for the protocol.
Keep singular `import` for a module alias.

Quote a file path containing spaces, parentheses or a comment marker,
for example `imports helper "my files/rows.vive"`.

`import std/search` opens a Core file. `import std.search` gives
the value module the qualifier `search`. Use `as s` to choose
a different qualifier.

If `right_of` lends a fresh integer reference on success, the
caller's declared word result asks for its value. Use
`r := right_of(&p)?` to keep the reference.

A logical procedure can `return src[..cut], src[cut..]` to lend two
windows. On implicit refusal, the return releases any earlier loans it
opened unless the refusal exit retains them. Explicit handlers and
earlier assignments still need their own cleanup.

Use `fma(a, b, c)` when you want the product and sum rounded once.
Keep `a * b + c` when separate roundings matter. In a floating context
`static(7 / 2)` gives 3.5. In `f32(7 / 2)` the integer division gives 3
before the conversion.

In a logical procedure with `x:u8` and `k:word`, `x >>% k` uses
`k` modulo 8. Keep `x >>% u8(k)?` if counts above 255 should refuse.
For `k = 256`, the shorter form returns `x`.

Keep digits together in an array count. Write `u8[12]` for twelve
bytes or `u8[1+2]` for three. In a value expression, `[1 2]` constructs
two elements.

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

Mark a family or fragment used by another module with `pub`. For example,
write `pub family Tables(rows)` or `pub asm fragment Shuffle(width)`.
Prefix every fragment use with `expand`, including inside another fragment.
For example, write `expand Clamp(dst, n, limit)` or `expand Finish()`.
Keep calls to procedures of the same name unchanged. The fragment's
statements use the caller's refusal path.

### Braced value functions

| Task | Existing form | Alternative |
| --- | --- | --- |
| Update a value by one | `i = i + 1;` | `i++;` |
| Update a value field | `row.total = row.total - (a + b);` | `row.total -= a + b;` |
| Return early | `if b == 0 { return Err(1); }` | `if b == 0 return Err(1);` |
| Handle a tagged value | `Ok(v) := get(k) else { return 0; }` | `Ok(v) := get(k) else return 0;` |
| Group value parameters | `f(x:N, y:N)` | `f(x y:N)`. Calls still use commas. |
| Group value fields | `record Pair { low:N; high:N; }` | `record Pair { low high:N; }` |
| Infer a private value helper | `square(n:Count) -> Total { ... }` | `square(n) { ... }` when its uses fix both types |
| Return a value | `pub twice(x:N) -> N { return x+x; }` | `pub twice(x:N) -> N => x+x;` |
| Choose a returned value | `{ if a < b { return a; } return b; }` | `=> if a < b then a else b;` |
| Declare a nominal domain | `domain Word = 0..18446744073709551615;` | `domain Word = word;` |

A public record with built-in integer or Boolean fields and no
layout or permission annotations works in value and place functions.
For example, declare `pub record Count { value:word; }` once. After
`import types as t;`, both callers can write `c := t.Count(n);`.
In a value function use `c.value`. In a place function use `unpack(c, out);`.

In a value module, `sum Choice { Empty, Item(N) }` still declares a type.
You can use `sum` as a function, local or field name.

After `import std.vector as v;`, `size(view xs) => v.len(xs);`
infers the private helper’s resource and result types. Keep annotations
on byte and word views, `edit` and `take` inputs, and owning results.

### Physical procedures

| Task | Existing form | Alternative |
| --- | --- | --- |
| Type each Core slot | `proc f in x:word y:word out?:word` | `proc f(x y out?:word)` |
| Declare scratch slots | `locals i:word j:word` | `locals i j:word` |

Retain both `ok` and `err` clauses on a physical header. In parentheses
a type and mode apply to the whole group, but `?` applies to one slot.
**`in x y:word` leaves x vacant. `(x y:word)` makes both inputs live.**
Keep `in` for entries with untyped slots, frame references or grants.

In a parenthesized or braced physical header, `read x y:word`
keeps both scalars read-only. Use `edit state:State` to publish
edits to an object retained on both exits. Native callers pass that
object by address. A native scalar still passes by value.
Publish a changed scalar as a separate result. To name a slot
`read`, `edit` or `val`, attach its type, e.g. `edit:word`.

`emit-core-export` can group consecutive slots of the same type
and mode in parentheses. If a script reads slot order by splitting
an old `in` header, use `./vive signature FILE --entry NAME`
to read the individual slots.

For more examples, see [Writing Vive](agent-guide.md) and the
[Surface syntax guide](../surface/SYNTAX.md).
