# Writing Vive

Start CPU code with an indented logical procedure (`fn`). Request only necessary permissions. Decide what to return on **both** success and refusal. Choose storage, write a caller that distinguishes the exits and check with the matching driver.

Use the guide from your compiler revision. Each named block is a complete file. Group files by directory prefix. Inline spellings are fragments. Preserve the source form of an existing API.

**Find a pattern.** Contracts and scalar control flow §§2–4 · records and loans §5 · codecs and traversal §§6–7 · ownership and collections §§8–9 · interfaces and generated code §§10–11 · I/O and workers §12 · braced modules §§13–14 · physical Core §15 · packages and C §16 · diagnostics §17.

## 1. Choose a source form and run it

| Task | Source to write | Command from the checkout root |
| --- | --- | --- |
| Operations on bytes, typed rows, owners or several results | Indented `fn`, one statement per line, public unless `private` | `core/.lake/build/bin/vive check file.vive` |
| Bounded calculations and tagged values | `module name;`, braced value functions, explicit `pub` | `./surface/vive check file.vive` |
| Typed module with exported procedures | `module name;`, braced `pub fn` with place contracts | `core/.lake/build/bin/vive check file.vive` |
| Exact slots, instructions, exits or scheduling | Physical `proc` with a frame and explicit continuations | `core/.lake/build/bin/vive check file.vive` |
| Application, native tests, shared code or host exports | Project directory containing `vive.toml` | `./vive check DIR` |

**Check the driver.** With a file, `./vive check` and `./vive run` select a separate numeric research language. Pass a **directory** there for packages. The `vive-compiler` wheel handles Core files and packages.

Use Python 3.11+, Clang and elan with `lake` on PATH. From the checkout root, `./dev build` uses `core/lean-toolchain`. Set `V=core/.lake/build/bin/vive`. With a wheel use `python -m vive --version` and `python -m vive package ...` without building Lean.

### Smallest useful project

`demo/vive.toml`

```toml
[package]
name = "scores"
version = "1"

[bin]
scores = "main"

[test]
boundaries = "test_score"
```

`demo/lib.vive`

```vive
places: word

fn score(n) => n * 3 + 1

fn main() =>
  score(5)?

fn test_score()
  guard score(0)? == 1
  guard score(5)? == 16
  if try score(word.max, unexpected) fail
```

`lib.vive` is the default source. `places: word` defaults unannotated places to word. `=>` gives one anonymous result. The final expression supplies it. `?` propagates refusal, including overflow here. The last test fails on unexpected success.

```sh
./vive check demo
./vive test demo
./vive package run demo --entry score --inputs 5
./vive build demo
```

Expect `boundaries: exit 0` and `{"status":"ok","result":16}`. `demo/.vive-build/scores` or `./vive run demo --bin scores` has **exit code 16**. `[bin]` and `[test]` entries are public with no inputs. Test private helpers through public tests omitted from `[exports]`. Return nothing for exit 0 or a word in 0..255 for that exit code. Refusal or larger values exit 1. Print through I/O.

Run `$V run demo/lib.vive score 5` for one integer. Refusal can print `{"status":"err","result":null}` with shell status 0. For tuples or borrowed input use `$V opt inspect FILE NAME --emit reference -- hex:010203 0`. With a wheel use `vive package run DIR --entry NAME --inputs hex:010203 0`. Put the file in a package and move standard imports to its manifest (§9). `hex:010203` supplies three bytes, `span:10,20,30` three words. Wrap other shapes in a caller returning words.

### Keep the grammars separate

In indented files use `#` comments, indentation, `word`, `bytes`, `T[]`, `fn` and `return x`. No colon after `if`, no block braces, no trailing semicolon or `end` on `fn`. In braced value modules use `//` comments, `pub f(x:N) -> N { return x; }`, declared domains, `Bool`, `Bytes` and `Result[T,E]`. A braced `pub fn` still uses **place** types and exits. Adding `fn` to a value function changes the declaration.

Before interpreting shorthand check imports, `places`, `arithmetic`, `signature`, namespaces and aliases. Give public boundaries explicit types.

## 2. Design a procedure from its exits

A **place** is typed storage, live or vacant. Logical success results follow `->` in order. Physical frames include retained inputs. Trace each exit separately. Cross off moved owners, add returned owners and check that every loan still has live backing before choosing a cleanup path.

| Declaration on `fn` | How to pass a named place | What the caller observes |
| --- | --- | --- |
| `x:T` | `x` | Retained input. Ordinary scalar inputs are read-only. For a descriptor, also check its access to the referent. |
| `val x:word` | `x` | Detached scalar value. Callee can change its copy. Caller keeps its original. |
| `edit x:T` | `edit x` | Callee may update the place. Earlier updates survive refusal. |
| `take x:T` | `move x` | The callee receives custody. An exit retains `x` only if it lists `x`. |
| `x:&T` | `&item` or an existing reference | Shared borrow. The owner stays live. |
| `?out:T` | A vacant destination in a frame call | Reserved slot, possibly between inputs. Each exit says whether it is live. |
| `-> out:T` | Bind the returned value | Fresh success output. Add `! out` if also published on refusal. |
| `! reason:T` | Supply a destination in a frame call | Fresh refusal output. A success-only slot stays vacant on refusal. |

**Keep the ownership policy in the header.** `take item:T ! item` returns the item on refusal. Bare `take item:T` consumes it on both exits. Unchanged ordinary and edited inputs need no repetition after `->` or `!`. Success and refusal can return different numbers and types of values. `!` describes liveness if refusal occurs.

`meter.vive`

```vive
places: word

private fn charge(edit balance, amount) -> before ! deficit
  if amount > balance fail amount -% balance
  old := balance
  balance = balance -% amount
  return old

fn settle(val balance, amount) -> left short
  if try charge(edit balance, amount, before, deficit)
    return balance 0
  else
    return balance deficit
```

`settle(9,6)` returns `3,0`. `settle(4,6)` **succeeds** with `4,2` by handling the inner refusal. The branch ensures each `-%` computes a nonnegative difference. Checked `-` would introduce a refusal edge with `deficit` still vacant. `val balance` lets `settle` edit its own copy. Expose `edit balance` instead if the caller's place must change.

### Spell the types and modes once

- `fn f(a b:word, edit row:Row, val step:u8)` groups adjacent names up to the type. The mode goes before the group. `fn f a b:word edit row:Row val step:u8` also works. Separate expression operands with commas.
- For an anonymous result write `-> :word`. With `places: word`, use `=>`. For a named result write `-> size:word` or `-> size` with that default. `-> word` names a **place** called `word`. Use `fn twice x:word -> :word = x * 2` for a single expression.
- `-> hi lo:u8 count:word` gives both `hi` and `lo` type `u8`. In `! count reason:u8` each name is individual. Here `count` keeps its type. Separate unlike groups with commas.
- `places row:Row done:bool` gives named defaults throughout following bodies and headers. `signature: row:Row` gives a header-only default. `signature edit: row:Row` also supplies its input mode. Explicit annotations take precedence. Imported files keep their own settings.
- A body with filled outputs can end or use bare `return`. `return a, b + 1` publishes values in declared order. `fail` takes the refusal exit. `fail code` supplies its declared result. `guard predicate` propagates refusal on false. Satisfy the refusal contract even for a failed bounds check inside an expression.

### Bind, assign or alias

| Intention | Spelling |
| --- | --- |
| Infer a new name in this block | `x := expr` |
| Give the type and optionally the initial value | `let x:u32`, `let x:u32 = 7` |
| Write through an existing place | `x = expr`, `row.count++`, `i--`, `dst[i] = v` |
| Use one name after several branches | Declare it outside, write it with `=` on every reaching path |
| Keep referring to an original field | `place total = row.count` |
| Read a copy now | `saved := row.count` |
| Transfer existing storage | `move item` as a consuming operand |
| Take a reference | `r := &item` |

`=` can introduce a procedure-local place. Prefer `:=` inside a block, `let` for ambiguous types. Nested `:=` can shadow outer names visible in the initializer. Declare primitive destinations before use. A vacant slot has no readable value.

**An output is live as soon as you assign it.** If `-> total` is success-only, do not set `total = 0` and accumulate into it across fallible steps. Use `acc := 0`, update `acc`, then `return acc`. Use `-> total ! total` only when the caller really needs partial progress.

At joins, read only places live on every edge. Restore loans and owners before looping. If `if try f(src, x)` introduces a scalar `x` inside a loop, it starts vacant on every visit, even when the refusal arm assigns it. For an existing place that must be vacant, `drop x` after use on every live back edge. Join different owners with a variant or finish paths separately.

## 3. Choose arithmetic before writing expressions

Here `word` is unsigned 64-bit. Fixed widths are `u8 u16 u32 u64 i8 i16 i32 i64`. Use `bool` for truth, `f32 f64` for floats. Word conditions test nonzero. Comparisons assign 0 or 1 to words. `type Delta = range<-60,60,i16>` fixes inclusive bounds and storage. `type Index = word` aliases word. Separate structs distinguish roles.

### Range, width and order of evaluation

| Need | Expression or rule |
| --- | --- |
| A value that fits the promised type | `T(x)` checks conversion. Widening into a containing integer domain can be implicit. |
| A wide intermediate | Convert an operand **before** the operation. `word(x + 1)` still adds at the type of `x`. |
| Wrap at the operand width | `+%`, `-%`, `*%`, `<<%`, `>>%`. For a word, wrapping shifts reduce the count modulo 64. |
| A bit pattern | `u8.from_bits(x)` keeps the low byte. `i8.from_bits(255)` is −1. `u8(x)` refuses for 256. |
| A type limit | `T.min`, `T.max`. Use `word.max` for the largest unsigned word. |
| A bit field | `x.bits[start,width]`, e.g. `x.bits[4,3]` reads bits 4 through 6. `x.msb`, `x.high`, `x.low` select the top bit or either half as words. |
| Bit counts | With `let n:word`, `clz n x` / `ctz n x` count leading / trailing zeroes in a word, 64 for zero. `std/bit_count.vive` gives `bits_count_ones(x)?`. |

`bitmap_exchange(edit words, bit, value, base)?` in `std/bitmap.vive` checks the index in `mutview<word>`, sets the bit to `value != 0` and returns its old value. `base` counts words, default 0.

`a && b`, `a || b` and `if test then x else y` skip unselected operands. `min` and `max` evaluate two or more operands left to right. Avoid defaulting a signed conditional or type limit to word. Write `let pick:i64 = if early then a else b` and `let lo:i16 = i16.min`.

By default `+ - *`, unary minus and shifts check their results. Zero divisors refuse. Signed division truncates toward zero, arithmetic right shift rounds down. Signed minimum divided by −1 overflows. Remainder succeeds with zero. Parenthesize masks and comparisons. `& | ^` operate on bits, `!` negates a condition. Compare signed and unsigned in a common domain.

`arithmetic wrapping` and `arithmetic checked` affect subsequent logical bodies in that file. `defaults word checked` sets both defaults. Pin one body with `fn name [wrapping] ...` or `[checked]`. Wrapping still checks bounds and rejects zero divisors. Keep sizes and offsets checked. Use modular arithmetic for hashes and bit operations.

`sizes.vive`

```vive
places: word

fn pages(n, per_page) =>
  guard per_page != 0
  q := n / per_page
  if n % per_page == 0 return q
  return q + 1

fn fits(start count limit) -> :bool
  return start <= limit && count <= limit - start

fn next_index(x:u8) => word(x) + 1
fn next_byte(x:u8) -> :u8 = x +% 1

type Delta = range<-60,60,i16>
fn change(x y:i16) -> :Delta = Delta(i32(x) - i32(y))
```

`pages` rounds up without `n + per_page - 1`. `fits` admits an empty interval at the end and skips underflow. `next_index(255)` gives 256, `next_byte(255)` gives 0. Typed operands can widen together. Untyped literals, shift counts and wider outputs leave earlier arithmetic unchanged. In `(x + 1) + y` a wider y arrives too late.

Import `std/bit_indices.vive` and indent a loop body under `expand EachBit i mask` to visit only set bits, low to high. It snapshots the mask. `DrainBits` clears each bit before the body, `ScanBits` only on advancing.

### Compute before narrowing

`scale.vive`

```vive
import std/word_product.vive

fn scaled(a b divisor:word) -> :word
  hi lo := product(a, b)?
  q r := wide_divmod(hi, lo, divisor)?
  return q
```

`product` returns the high and low words. `wide_divmod` requires a nonzero divisor and a quotient that fits one word. If all three inputs are `word.max`, `scaled` returns `word.max`. `(a *% b) / divisor` would lose the high bits.

### Floating point

`float.vive`

```vive
fn affine(a b c:f32) -> :f32 = a * b + c

fn from_wire(bits:word) -> :word
  x := f32.from_bits(bits)?
  y := affine(x, 2.0, 1.0)?
  return y.bits
```

`f32(n)` converts a number. `f32.from_bits(raw)?` decodes a binary32 pattern and refuses nonzero upper bits. `f64.from_bits(raw)` accepts all 64 bits. Keep both operands at the same precision. Multiplication and addition round separately. For a single rounding declare `let r:f32`, then write `fp.fma r a b c` with binary32 inputs.

Default rounding is nearest, ties to even. Floating division by zero follows IEEE rules. Arithmetic permits **any quiet NaN** when the result is NaN. Reference canonicalizes it. Native payloads can differ. Bit transport preserves patterns including signed zero and NaN payloads.

Within `with ambient`, covered floating operators use the host thread’s environment. Grant the containing file authority in `[native].trust`. Use `[checked ambient]` for an entire procedure, `[checked]` to select ordinary arithmetic. Calls use the callee’s lexical policy.

## 4. Compose calls, branches and loops

### Choose the call form by what happens on refusal

| Form | Use |
| --- | --- |
| `y := parse(src)?` | Bind one result. Propagate refusal to the active handler or enclosing refusal exit. |
| `lo hi := split(x)?` | Bind several success results in `->` order. `return split(x)?` forwards a compatible tuple. |
| `put(edit dst, x)?` | Perform an operation with no success result. |
| `if try parse(src, y)` | Name the whole frame. The body sees success, `else` sees refusal. |
| `if !try parse(src, y) return 0` | Handle refusal locally and continue with `y` on success. |
| `invoke parse src y ?` | Pass physical places in declaration order, including output slots. |
| `invoke parse src y else bad` | Continue on success, branch to `bad:` on refusal. |
| `invoke parse src y -> good, bad` | Name both continuations. `either` joins them only when their states permit it. |

A **result call** supplies live inputs. A **frame call** lists all parameters including each `?slot` in position, then fresh success and failure places. A place shared by exits occurs once.

`bounds.vive`

```vive
places: word

private fn interval(?first, start, count) -> first past
  stop := start + count
  return start stop

fn span_length(start, count) =>
  if !try interval(lo, start, count, hi) return 0
  return hi - lo

fn endpoints(start, count) -> a b
  return interval(start, count)?

private fn peek(src:bytes, i) => src[i]

fn following(src:bytes, n index) =>
  if try peek(src[..n], index + 1, octet) return octet
  return 256
```

`span_length` maps overflow and empty intervals to zero. `endpoints` distinguishes them.

In `following`, overflow of `index + 1` propagates. An invalid window or refused read takes the false branch and returns 256. **Window failure skips the callee**, leaving its error slots vacant. Form the view first when branching on a call whose error payload you need.

### Evaluate once, publish deliberately

Result calls preserve earlier scalar arguments across later edits, evaluating left to right. Frame calls pass live places after computing arguments. Save earlier values explicitly.

Tuple assignment stages all values before writing. Swap with `a b = b a` or `r.x, r.y = r.y, r.x`. Separate compound expressions with commas. `set r(...)` writes sequentially. In `x y := f(a)?, g(b)?`, edits by f survive g’s refusal. For atomic updates, validate in locals before committing. For partial progress, publish a counter or cursor on both exits.

### Branches and iteration

`control.vive`

```vive
places: word

fn mode(name:bytes) =>
  match name
    "r" | "read" => return 1
    "w" | "write" => return 2
    _ => fail

fn width(n) =>
  n <= u8.max => 1
  n <= u16.max => 2
  n <= u32.max => 4
  8

fn priority(urgent ready) -> rank
  rank =
    urgent => 3
    ready => 2
    _ => 1

fn gcd(val a b) =>
  while b != 0
    a b = b, a % b
  return a

fn odds(start, stop) =>
  count := 0
  for i in start..stop
    if (i & 1) == 0 continue
    count += 1
  return count
```

- Indent under `if test`. Align `else` with `if`. Inline use `if test then x += 1`. Before `break`, `continue`, `fail` or `return` omit `then`.
- `if test then x else y` selects a value. Standalone `test => a, b` returns on true. An anonymous result can end in a fallback expression. Final `f(x)?` drops partial results on refusal.
- `dst[i] |= active => mask` updates and **continues**. When `active` is false, it skips both the index and the value. For several alternatives, indent them under `dst[i] =` or `dst[i] |=`. The first match wins. Use a final `_ =>` if a fresh place needs a value on every path.
- `match` on integers or byte strings groups alternatives with `|`. Fall through by default or use `_ => fail`. Indent assignments and calls without results **below** `Tag =>`. Quoted arms match whole strings including embedded zeroes.
- `x in a..b` excludes `b`, `x in a..=b` includes it, `x in [2 5 9]` tests a set. `x in "ABC"` tests a **single byte** against the three alternatives. `guard a, b` checks predicates in order.
- `for i in ..n` starts at 0. `repeat n` needs no index. `repeat` with a child block and matching `until done` runs at least once. Backwards, start at n and decrement under `while i > 0` before indexing.
- After `while 1` with all successes inside, end with `fail`. Implicit success would require live results.

## 5. Represent data and lend it to a caller

### Products, field names and edits

`struct` is public with C layout, `copy` and `forget`. Use `private record Pair a b:word derive copy forget`. Records lacking `forget` need disposal. Owned fields restrict permissions. `repr C` includes padding. Specify wire encoding separately. `private record Item read id:word seal:word` exposes only id. Equality needs visible, comparable fields and ignores padding. Avoid keywords like `sum` in field names.

`region.vive`

```vive
struct Point x y:word
struct Region origin(*):Point w h:u16

fn region(x y:word, w h:u16) -> :Region
  origin := Point(..)
  return Region(..)

fn translate(edit r:Region, dx dy:word)
  r.x, r.y = r.x + dx, r.y + dy

fn area(r:&Region) -> :word
  return word(r.w) * word(r.h)

fn measure(dx dy:word) -> :word
  r := region(1, 2, 4, 5)?
  translate(edit r, dx, dy)?
  return area(&r)? + r.origin.x
```

`origin(*):Point` promotes both fields of the nested Point, `origin(x):Point` just x. If y overflows, `translate` preserves both coordinates. Sequential `set r.origin(x: r.x + dx, y: r.y + dy)` could already have changed x.

| Need | Spelling |
| --- | --- |
| Construct in field order | `Point(2, 7)` or `let p:Point = .(2 7)` |
| Fill matching names | `Point(..)`, `Point(..src, y: 1)` |
| Fill remaining fields with checked zeroes | `Region(..0)`, `let cells:Point[4] = ..0` |
| Copy selected fields | `x y := ..p` or `x := p.x` |
| Name fields as places | `place ..p`, `place p(x y)`, `place horizontal = p.x` |
| Open header fields | `fn distance(..p:&Point) -> :word`, `fn reset(edit p(x):Point)` |
| Update in order | `set p(x, y: x + 1)` reads local x |
| Transfer fields | `pack pair left right`, `unpack pair left right` with appropriate live sources and vacant destinations |

In `fn reset(edit ..p:Point, x:word)`, `y = x` assigns the argument to `p.y`. Parameters, results and explicit selections outrank wildcards. Select fields to resolve competing wildcards.

`with edit item as ..` opens disjoint fields. Both exits retain prior edits. `place cell = rows[i]` saves i and follows that position in the **current** collection. Aliases hold no loan, references borrow and copies preserve snapshots.

### Borrow a field of an unknown type

`pair.vive`

```vive
record Pair<A,B> left:A right:B

fn right_of<A,B>(pair:&Pair<A,B>) -> out:&B@pair
  return &pair.right

fn second(x y:word) -> :word
  using p := Pair<word,word>(x, y)
  r := right_of(&p)?
  let value:word
  dup value r
  return value
```

`&T` means `ref<T>`. `&B@pair` borrows from the caller’s pair, even for an owning B. A temporary cannot back this result. Given `r:&T`, **`return &r` lends T again**. `return r` would copy the reference. `dup value r` copies T and requires a copyable referent.

Keep each parent alive through the last use of its loans. Before moving, dropping, reallocating or editing the backing, end the loan with a smaller scope or `drop` the reference. The owner survives. Shared readers may overlap. Give a writer a disjoint field or window. `edit r:&T` permits editing the reference place. The referent stays shared.

### Sum types

`actions.vive`

```vive
variant Action = Keep | Set n:word | Scale n:word derive copy forget

fn apply(take action:Action, previous:word) -> :word
  match action
    Keep => return previous
    Set(n) => return n
    Scale(n) => return previous * n

fn update(previous factor:word) -> :word
  let action:Action = Scale(factor)
  return apply(move action, previous)?
```

Type the destination of a variant constructor, e.g. `let a:Action = Keep()`. Test `a.tag == Action::Set`. An exhaustive match transfers payloads from a value or lends active fields from a reference. `case(item, Some, value)?` refuses a mismatch. Restore consumed owners before joining or exit separately.

Import `std/option.vive` for `Option<T>`, `Some(...)`, `None()`. `option_ref(&opt)?` lends the payload. `option_take(edit opt)?` extracts it, installing None. `option_put(edit opt, move item)?` accepts only into None and returns the item on refusal. To edit an installed payload, indent under `with edit opt as Some(value)?`. A mismatch refuses. Either exit restores the arm with prior edits. Nested fields work too, e.g. `with edit row.data as Chunk(buf)?`.

## 6. Parse and write bytes

Use `bytes` for borrowed input and `edit dst:mutbytes` for exclusive output. `"A\x00é"` has four bytes and no terminator. Pass a literal directly to a helper. To name it, declare `let text:bytes` then `bytes.window text "AB" 0 2 ?`. `text := "AB"` fails. Compare complete views with `a == b` or `a != b`. Test for an ASCII delimiter with `src[i] == 58` or `src[i] in ":"`. `src.len` counts bytes. `src[i]` reads one octet as a word. A store of a word above 255 refuses. Mask explicitly if the format calls for truncation.

### Separate validation from commitment

`packet.vive`

```vive
import std/byte_copy.vive

fn field(src:bytes, edit pos:word) -> part:bytes@src
  n := src.u16be[pos]
  start := pos + 2
  stop := start + n
  part = src[start,n]
  pos = stop

fn checksum(src:bytes) -> :word
  pos := 0
  payload := field(src, edit pos)?
  guard pos == src.len
  acc := 0
  for b in payload
    acc += b
  return acc

fn encode(src:bytes, edit dst:mutbytes) -> :word
  guard src.len <= u16.max
  needed := src.len + 2
  guard dst.len >= needed
  dst.u16be[0] = src.len
  byte_copy_into(src, edit dst[2,src.len])?
  return needed

fn example() -> :word
  let buf:u8[8] = ..0
  used := encode("OK", edit buf[..])?
  return checksum(buf[..used])?
```

`field` consumes a prefix, advancing only after reading the entire payload. `checksum` rejects trailing bytes. It gives 0 on `hex:0000`, 154 on the encoding of “OK”, and refuses truncated input. `encode` validates width and total extent before writing. Its source and destination must be disjoint.

### Return a window, preserve its origin

`halves.vive`

```vive
fn split(src:bytes, cut:word) -> front back:bytes
  front = src[..cut]
  on fail drop(front)
  back = src[cut..]

fn lengths(src:bytes, cut:word) -> left right:word
  a b := split(src, cut)?
  return a.len, b.len
```

Both results borrow from `src`, the only compatible input. Run `vive signature halves.vive --entry split` to see `bytes@src` for each one. If the second window refuses, `on fail` releases `front`.

Vive infers the lender from the signature of an ordinary `fn`. A reference or slice can borrow a field of an input with a different element type. If several inputs qualify, write `@src` to name one, or `@left|right` to allow either. An edited record without an anchor may own the storage, so name each window's lender in that case. Scoped positions always name their anchors. See the [loan rules](../surface/spec/SPEC.md#vc-005).

A helper can return read-only bytes from a shared reference or a byte slice. For example, `fn prefix(row:&u8[4], n:word) -> :bytes = row[..n]` borrows from `row`. The caller can keep the result in a local `bytes[]` table while `row` stays live. If an input window also qualifies, Vive infers the window as the lender. Write `@row` to select the shared storage or `@row|input` to allow both. To borrow from a slice you compute at the call site, bind it to a local first so it outlives the call.

To return scalars and one window, compute the scalars first. Then write `return kind, stop, src[start,size]`. You can also construct the window directly in its result slot. Returning or moving a local copy of the descriptor doesn't forward the loan.

### Know the unit of every index

| Expression | Meaning |
| --- | --- |
| `src[first,count]` | Start and **length**. A zero-length window at the end is valid. |
| `src[first..stop]` | Start and **exclusive end**. `[..stop]`, `[first..]`, `[..]` omit endpoints. |
| `edit dst[offset,size]` | Lend an exclusive window for a call. |
| `src.u32le[at]` | Read four little-endian bytes starting at **byte offset** at. |
| `dst.u16be[at] = value` | Store two big-endian bytes. The field and value must fit. |
| `samples:bytes<u24be>` | `samples[i]` begins at byte `3*i`. `.len` counts complete cells, `.stride` is 3, `.bytes` includes any tail. |
| `for i, v in src.u32le` | i is a **cell index**. v is the next whole decoded word. |
| `src[4..].u32le`, `src.u32le[4..]` | The first skips four bytes. The second skips four cells. |

Use `u8`, `u16le`, `u16be`, `u24le`, `u24be`, `u32le`, `u32be`, `u64le`, `u64be` for common wire integers. The corresponding `f32le`, `f32be`, `f64le`, `f64be` carry floating patterns. Reject incomplete tails before whole-cell traversal, which skips them. Read signed cells with `i16.from_bits(src.u16le[i])`. Write `dst.u16le[i] = u16.from_bits(i16(x))` to check range and retain exactly 16 bits. `i16(x).bits` alone sign-extends negative values to a full word.

`layout.vive`

```vive
packed Header magic:u16be[0] version:u8[2] lanes:u32le

fn lane(src:bytes, i:word) -> :word
  guard src.Header.magic == 0xcafe
  guard src.Header.version == 1
  data := src[3..]
  guard data.len % 4 == 0
  return data.Header.lanes[i]
```

In a packed declaration a bracketed constant pins **one byte offset**. A field without a bracketed offset describes a sequence of cells from the start. Layouts may overlap. The example applies the same layout to a new origin for the lanes. These operations need no host cast or aligned pointer.

For fields that cross octet boundaries, use `std/cursor.vive`.

`bits.vive`

```vive
import std/cursor.vive

fn fields(data:bytes, width:word) -> prefix value:word
  using cursor := bit_cursor_open_be(data, 0, data.len * 8)?
  tag := bit_cursor_read(data, edit cursor, 3)?
  n := bit_cursor_read(data, edit cursor, width)?
  return tag n
```

On `hex:af 5`, the first three bits are 5, the rest 15. `bit_cursor_open_le` chooses the other bit order. For octet windows use `byte_cursor_open` and `byte_cursor_read`. Pass the original descriptor each time. A peek leaves the cursor stationary. To speculate, fork with `cursor_fork(data, cursor)?`. Drop the trial to abandon it or use `cursor_commit(data, edit cursor, move trial)?` to adopt a narrower unread interval. Refused commit retains the trial.

### Sequential progress

`read src[edit p] u8(tag) u16be(length)` and `write dst[edit p] u8(tag) u16be(length)` advance the cursor as fields complete. A short later field keeps the earlier progress. For a retryable read, stage fields and cursor locally until success. A private cursor alone cannot undo a write.

`text.vive`

```vive
import std/ascii.vive

fn ratio(src:bytes) -> numerator denominator:word
  stop a := ascii_uint_exact(src, 0, word.max)?
  guard src[stop] == 47
  b := ascii_decimal(src[stop + 1..], word.max)?
  guard b != 0
  return a b

fn decimal_roundtrip(n:word) -> :word
  let buf:u8[20] = ..0
  used := ascii_write_decimal(buf[..], 0, n)?
  return ascii_decimal(buf[..used], word.max)?
```

`ascii_uint_exact` reads a nonempty digit prefix within the limit. `ascii_uint` consumes all digits and returns next index, saturated value and overflow flag. `ascii_decimal` requires the entire view to be a decimal field. Here 47 is the byte for a slash. `"7/12"` succeeds, `"7/"`, `"7/0"` and `"7/2x"` refuse.

`ascii_write_decimal(dst, at, n)?` returns the end offset. Its signature says `dst:mutbytes`, so pass `dst` without `edit`. The mutable view grants write access to the bytes even though the descriptor is retained. Match the formal mode for each operation. Budget 20 bytes for a full word in decimal and one more if appending a newline.

In `std/byte_copy.vive`, `byte_copy(src, edit dst)?` returns length. `byte_copy_range(src, edit dst, read, write, count)?` prechecks both windows. For overlap use `byte_move(edit data, read, write, count)?` from `std/byte_ranges.vive`. It prechecks both ranges. `byte_translate(src, table, edit dst)?` from `std/byte_translate.vive` retains earlier stores on a missing table or destination byte.

### Validate text without allocating

`unicode.vive`

```vive
import std/utf8_borrow.vive
places: word

fn status(src:bytes) -> ok prefix bad
  if try invoke utf8_validate(src, n, width)
    return 1 n 0
  return 0 n width

fn width_of(data:bytes, first stop) =>
  invoke utf8_from_bytes data view valid error ?
  using view
  invoke utf8_borrow_get data view first stop part ?
  using part
  return utf8_borrow_len(data, edit part)?
```

On success n counts all bytes. On refusal n counts the valid prefix and width the invalid sequence, zero for an incomplete suffix. To propagate refusal use `invoke utf8_validate src valid error ?`. After validation, count bytes outside `0x80..=0xbf` for Unicode scalars. Byte, scalar and displayed character counts can differ.

`utf8_from_bytes` creates a `BorrowedStr@data`. Pass the same data descriptor to its operations. `width_of` selects byte offsets at scalar boundaries. It returns 2 on `hex:61c3a9 1 3` and refuses on `hex:61c3a9 1 2`. For independent ownership use `std/utf8.vive` and `utf8_string_from_bytes`.

### Use a codec before hand-writing a byte loop

`codec.vive`

```vive
import std/serialization.vive
import std/json.vive
import std/byte_buffer.vive

fn quoted(src:bytes) -> :buffer<u8>
  n := json_quoted_len(src)?
  using on fail buf := byte_buffer_zeroed(n)?
  at := 0
  end := json_quote(src, edit buf[..], edit at)?
  return move buf

fn check_quote(src expected:bytes) -> :word
  first count next := frame_read(src, 0)?
  guard next == src.len
  using token := quoted(src[first,count])?
  guard token[..] == expected
  return token.len
```

`check_quote` on `hex:02610a hex:22615c753030306122` returns 9 for the quoted letter and escaped newline. `json_quoted_len(payload)?` validates UTF-8 and measures without allocation. `byte_buffer_zeroed(n)?` initializes n live bytes. `byte_buffer_copy(src)?` makes an independent copy. Only the live prefix is indexable.

| Module | Operations |
| --- | --- |
| `leb128_read` | `next value = src.uleb64_prefix(at)?` reads one canonical integer. Select `bounded=0` to truncate excess bits in a terminating tenth byte, or `minimal=0` to accept a redundant zero group. `if try uleb64_prefix src at bounded minimal next value issue` receives a `UlebFault` code on refusal. |
| `leb128` | `next value := uleb64_read(src, at)?` reads one canonical integer. Require `next == src.len` if trailing input is forbidden. `end := uleb64_write(dst, at, n)?` can write a prefix. To preflight, count one byte plus one for each nonzero successive `n >> 7`. |
| `serialization` | `frame_read` checks a canonical unsigned LEB128 length and payload. `frame_write(src, edit dst, at)?` checks space for both before writing and returns the end. |
| `json` | `json_quote` checks encoding and space first. `next size := json_unquote(src, at, edit dst)?` decodes one token into the destination prefix. A failed decode can leave partial output. |
| `byte_scans` | `ascii_prefix_length(data)?` and `byte_common_prefix(a, b)?` count matching bytes. |
| `crc32` | Start a word at `0xffffffff`, call `crc32_ieee_update(src, edit crc)?` for each piece and XOR the final word with `0xffffffff` for the usual reflected IEEE CRC-32. |

## 7. Work on sequences without copying them

| Type in a logical signature | Storage and operations |
| --- | --- |
| `T[N]` = `array<T,N>` | Fixed inline array. Initialize all elements on one line. `let a:u32[3] = .(3 5 8)`. |
| `T[]` = `slice<T>` | Shared slice of typed values. `&T[]` adds a reference to the slice descriptor. |
| `view<T>`, `mutview<T>` | Shared or exclusive view of contiguous, representable native objects. `.len` is elements, `.stride` bytes per element. |
| `span` | Borrowed sequence of words. |
| `owner` | Owned word allocation. `a[i]` reads a word. |
| `buffer<T>` | Owned growable storage with a live prefix. `len` and `capacity` differ. |
| `slots<T>` | Sparse storage with occupied and vacant positions. A valid index can still be empty. |
| `cell<T>` | Single owned heap cell. Index zero selects its item. |

`f(data[..cut], edit data[cut..])?` lends a prefix for reading and a disjoint suffix for writing. Both must fit. A signed index checks nonnegativity **after** evaluating its expression at the declared width. Unrestricted scalar slices can supply temporary shared native views. Such loans cannot grant writes or escape. `u8[3][2]` holds two rows of three bytes.

A local table such as `let rows:bytes[] = [header payload[..n]]` borrows both regions. Pass the table to a helper or choose a row. For `rows:bytes[]`, `part := rows[i][..n]` checks the row index, then borrows the first `n` bytes of that row for reading. You can also pass `rows[i][..n]` directly to a helper.
To choose the source first, write `part := (if use then data[start..] else rows[i])[..n]`. Only the selected arm runs.

### Choose what each visit does

`rows.vive`

```vive
namespace types Cloud
struct Point x y:i16

fn distance(rows:Point[]) -> :word
  sum := 0
  for p in &rows
    x := i64(p.x)
    y := i64(p.y)
    sum += word(x * x + y * y)
  return sum

fn shift(edit rows:mutview<Point>, dx:i16)
  for place p in rows
    p.x += dx

fn shifted(dx:i16) -> :word
  let ps:Point[2] = .(Point(0, -2), Point(4, 3))
  shift(edit ps, dx)?
  return distance(ps)?
```

`shifted(1)` gives 39. Widen before squaring. For atomic `shift`, check additions before writing. Importers use `CloudPoint` (§11).

- Pass an array or vector directly to a helper that takes `Row[]`. The call borrows its live elements. For a vector, the caller reads the length before computing the next argument. Use `items[first,count]` for a shorter interval.
- To keep a slice in the current procedure, write `let xs:Row[] = items[..]`. `for x in xs` copies, `for i, x in xs` adds the absolute index, and `for x in &xs` borrows. `row(x y)` opens selected fields.
- On native views use `for i, place row in rows` to access fields without copying. `in &rows` fails for `view<T>` and `mutview<T>`. `for place ..row in rows` opens all direct fields.
- `for set x in xs` updates a local, unchanged on empty input. `over start..stop` sets a half-open range once. Every reached access must fit.
- `where predicate` filters visits. **The first source sets the default extent.** A shorter later source at the same index can refuse after earlier edits.

`blend.vive`

```vive
fn blend(a b:view<u8>, edit dst:mutview<u8>)
  guard a.len == b.len, dst.len >= a.len
  for x y place z in a b dst
    z = u8((word(x) + word(y)) / 2)

fn sample() -> :word
  let a:u8[2] = .(128 255)
  let b:u8[2] = .(0 255)
  let dst:u8[2] = ..0
  blend(a, b, edit dst)?
  return word(dst[0]) + dst[1]
```

This yields 319. `for x y place z in a b dst where x` reads y even when x is zero. `for x place y z` defers both y and z. Modes persist until changed.

For ordered f32 [column sums](../core/std/README.md#fold-columns-of-a-byte-matrix) use `std/view_fold.vive` and `expand ColumnSums 32 dst src cols rows first pitch`. Pass signed byte strides as `word`. Handle zero rows first. Precheck both extents. Row zero seeds each sum.

### Traverse blocks and sorted data

`windows.vive`

```vive
import std/segments.vive
import std/slice_search.vive

fn first_mark(src:bytes, base count stride:word) -> index:word, found:word=0
  expand OffsetsFrom i at base count stride
    src[at] => i, 1
  return count

fn nonempty_blocks(src:bytes, width:word) -> :word
  hits := 0
  expand Chunks src.len width first count
    for b in src[first,count]
      if b
        hits += 1
        break
  return hits

fn locate(val key:word) -> pos found:word
  let values:word[4] = .(2 5 5 9)
  return slice_binary_search(edit values[..], &key)?
```

`first_mark` returns `i,1` on a nonzero byte, else `count,0`. Each reached visit checks `base + i * stride` and the read. `expand Offsets i at count stride` omits base. `expand Grid r c height width` rereads width per row. `break` exits the inner loop.

Scan contiguous windows directly. `Chunks` shortens the last chunk. Nonempty input requires positive width. `expand IndexedChunks n width i first count` adds an ordinal.

Search sorted inputs. `edit values[..]` lends an editable descriptor over shared elements. `val key` backs `&key`. `locate(5)` gives `1,1` (first equal), `locate(6)` gives `3,0` (insertion index). Check the flag. In `std/slice_compare.vive` use `slice_equal(left[..], right[..])?`.

### Sort by a key

`view_median_index(rows first mid last)?` reads three positions in a `view<T>`
and returns the middle position by ordered key. Ties follow the order of the
three arguments. Pass last, middle, first to reverse that tie order.

Use [`view_sort_unstable(edit rows[..])?`](../core/std/view_sort.vive)
to sort a borrowed view in place. To reproduce a heap sort that chooses
the right sibling on a tie and promotes a child with the same key as
its parent, call `view_heap_move_equal(edit rows[first, count])?`.
The slice checks that the whole range fits before sorting. Both sorts
can reorder equal keys. `view_swap_at(edit rows, i, j)?` validates both
records before exchanging them.

Stable radix sort needs unsigned keys, copyable rows and disjoint scratch at least as long.

`events.vive`

```vive
import std/radix_sort.vive

struct Event kind time source:word
signature Batch edit rows scratch:mutview<Event>
private fn at(e:Event) -> :word = e.time
private fn group(e:Event) -> :word = e.kind
instantiate StableRadixSort rank Batch rows.len i rows[i] scratch[i] [at group]

fn order(edit rows scratch:mutview<Event>)
  guard scratch.len >= rows.len
  rank(..)?

fn stable() -> :word
  let r:Event[3] = .(Event(2 0 0), Event(1 5 1), Event(1 5 2))
  let s:Event[3] = ..0
  order(edit r[..], edit s[..])?
  return 100*r[0].source + 10*r[1].source + r[2].source
```

`rank` has signature Batch. The **last** key is primary, so sort by kind then time. Sources 1 and 2 tie and retain their order, giving 120. Carry an original index per row to recover the permutation.

## 8. Transfer owners and clean up exactly once

Track owners by exit. A consuming procedure can return the same physical place.

### Scope a temporary or return a new owner

`envelope.vive`

```vive
record Envelope serial:word body:owner

fn make(serial value:word) -> packet:Envelope
  let body:owner
  owner.from body value ?
  using on fail body
  guard serial != 0
  return Envelope(serial, move body)

fn inspect(serial value:word) -> :word
  using packet := make(serial, value)?
  data := &packet.body
  return data[0]
```

`owner.from body value ?` allocates one word or leaves body vacant. Guard refusal releases body. On success the constructor moves body into packet. The caller drops packet after evaluating the result. In production, validate cheap independent conditions before allocating.

| Lifetime needed | Pattern |
| --- | --- |
| Local until block exit | `using v := make(...)?`, `using v:T = make(...)?`, or `using v` after initialization |
| Local in a shorter region | Indent a body under `using v`. The next sibling statement is outside it. |
| Transferred on success | `using on fail v := make(...)?`, then `return move v` or move it into a consumer |
| Result initialized early | `out = create(...)?` then `on fail drop(out)` before fallible work. On success leave out live. |
| Recover from subsequent refusal | `on fail return fallback`, `on fail drop(v)`, or `on fail` with an indented body |
| One exact lifetime boundary | `drop v` or `drop(a, b)` in order. Do not also schedule a drop. |

**Plain `using item` requires item to stay live** for disposal. Drops run in reverse registration order when leaving scope, including on explicit `fail`, loop exits and early return. Return operands evaluate first. For transfer on success choose `using on fail`, which installs `on fail drop(item)` after acquisition.

**Propagated refusal** from `?` or a false `guard` runs the nearest active handler. Falling through a handler continues to the preceding one or the outer refusal exit. **Explicit `fail` skips these handlers**, including `using on fail`. Use `guard valid` to trigger them. `fault()` unwinds separately.

### Handle a refused transfer

`mailbox.vive`

```vive
import std/option.vive

fn offer(edit slot:Option<owner>, take item:owner) ! item
  option_put(edit slot, move item)?

fn exchange(first second:word) -> :word
  using slot:Option<owner> = None()
  let a b:owner
  owner.from a first ?
  using on fail a
    offer(edit slot, move a)?
  owner.from b second ?
  if try slot.offer(move b)
    return 0
  using b
  using held := option_take(edit slot)?
  return held[0] + b[0]
```

The slot accepts a and refuses b unchanged. The method supplies `edit slot` and still requires `move b`. Scope the handler to the offer so it cannot drop a after transfer. `option_take` empties the slot. Even overflowing the sum releases both owners.

**A named operand needs `move` at a `take` input**, even a word. To retain a copyable local, pass a fresh expression like `word(i)`. A constructor or call like `make(k, x)?` can go straight into a consuming argument. Fresh disposable owners are dropped if a later operand fails or the callee returns them on refusal. To retry with the same item, bind it first and branch with `if try`.

### Require an explicit finish

`requests.vive`

```vive
resource Pending request:word
private record Receipt request:word

fn begin(id:word) -> work:Pending = Pending(id)

fn confirm(take work:Pending, reply:word) -> receipt:Receipt ! work
  guard work.request == reply
  unpack work n
  return Receipt(n)

fn cancel(take work:Pending)
  unpack work n

fn completed(id reply:word) -> :word
  work := begin(id)?
  if try confirm(move work, reply, receipt)
    drop receipt
    return 1
  cancel(move work)?
  return 0
```

Only its defining module constructs or unpacks a `resource`. Containers holding one inherit its settlement duty. A mismatch preserves Pending for retry or cancellation. Issue a receipt after completion. If reporting fails, retain it and retry only reporting. Avoid faults with obligations that cannot unwind.

### Build a recursive value

`chain.vive`

```vive
import std/box.vive
private variant Chain = Empty | Node key:word rest:Box<Chain>

fn newest(n:word) -> :word
  using chain:Chain = Empty()
  for i in ..n
    rest := box_new(move chain)?
    chain = Node(i, move rest)
  head := &chain
  match head
    Empty => return 0
    Node(k, tail) =>
      let value:word
      dup value k
      return value
```

Boxing breaks recursive layout. `box_new` returns the chain on refusal. `box_ref(&box)?` lends the contents, `box_take(move box)?` extracts them. Never overwrite the parent loan with `box_ref(link)?` because the child borrows it. For shared iteration, store nodes in a vector and follow predecessor indices. Disposal follows owned fields.

### Edit an installed value

`slots.vive`

```vive
record Bucket hits:word bytes:buffer<u8>

private fn visit(edit bucket:Bucket, index:word) -> :word
  bucket.hits++
  return word(bucket.bytes[index])

fn probe(cell index:word) -> seen value:word
  let table:slots<Bucket>
  slots.init table 2 ?
  using table
  let raw:buffer<u8>, initial:u8 = 65
  count := 3
  buffer.repeat raw count initial ?
  row := Bucket(0, move raw)
  using on fail row
    slots.put table 0 row ?
  if try edit.call(visit, table, cell, index, octet)
    return table[0].hits, octet
  return table[0].hits, 0
```

`probe(0,1)` returns `1,65`. `probe(0,3)` returns `1,0` because visit incremented hits before the bad index. On vacant slot 1 it returns `0,0` without running visit. `edit.call` handles selection and handler failures, restoring the resident on both exits. Use `visit(edit table[cell], index)?` to propagate refusal.

| Primitive | Effect on success |
| --- | --- |
| `buffer.init dst cap ?` | Allocate capacity with empty live prefix. |
| `buffer.repeat dst count seed ?` | Initialize count copies of seed. |
| `buffer.put dst item ?`, `buffer.take dst item ?` | Move item to the end within capacity, or move the last item out. |
| `slots.init store cap ?` | Create vacant slots. `.len` counts occupied slots. Indices must be below `.capacity`. |
| `slots.put store i item ?`, `slots.take store i item ?` | Move into a vacancy or move out an occupied item. |
| `slots.borrow ref store i ?` | Lend an occupied item. Test presence with `if try slots.has(store, i)`. |
| `slots.find i store start limit` | Find the first occupied slot in `[start,limit)` or return limit. Works through a shared reference. |
| `cell.new box item ?`, `cell.take box item` | Move into a stable heap cell, or consume the cell and recover its item. |

Bind `n := src.len` before `buffer.init dst n ?`. A refused put keeps its offer. Editing a resident avoids having to reinstall it on refusal.

## 9. Use the standard collections

**Standalone** `import std/NAME.vive` searches locally then in the installed library. In **packages**, put `std = { modules = ["NAME"] }` under `[dependencies]` and **remove corresponding imports**. Loading both ways can duplicate templates (“ambiguous collection”). Named, word and generic collections differ in signature.

### Vector and set

`distinct.vive`

```vive
import std/owned_vector.vive
import std/owned_hash_set.vive

fn distinct(input:word[]) -> values:Vector<word>
  using seen:HashSet<word> = set_init(0)?
  using on fail out:Vector<word> = vector_init(0)?
  for x in input
    inserted := set_insert(edit seen, word(x))?
    if inserted then vector_push(edit out, move x)?
  return move out

fn last() -> :word
  let input:word[5] = .(6 6 2 4 2)
  using xs := distinct(input)?
  guard xs.len == 3
  return vector_pop(edit xs)?
```

The set consumes even duplicates. The vector preserves first occurrence order, so popping gives 4. Empty input yields an empty vector whose pop refuses.

| Generic vector operation | Contract |
| --- | --- |
| `let xs:Vector<T> = vector_init(cap)?` | Empty live prefix with requested capacity. Supply a concrete T or a typed destination. |
| `vector_filled(n, x)?`, `vector_from_slice(src[..])?` | New owner containing copies. |
| `vector_reserve(edit xs, extra)?` | Room for **additional** items. May relocate storage. |
| `vector_push(edit xs, move item)?` | Append, growing as needed. On refusal keep xs and item. |
| `vector_push_reserved(edit xs, move item)?` | Append only within capacity. No growth. |
| `vector_insert(edit xs, i, move item)?` | Insert at an index up to the length. |
| `vector_remove(edit xs, i)?` | Return the removed owner, shift later elements. |
| `vector_swap(edit xs, i, j)?` | Exchange two residents in place, including move-only values. Equal indices are valid. |
| `vector_exchange(edit xs, i, edit item)?` | Swap one resident and a live local. |
| `vector_truncate(edit xs, n)?` | Drop the suffix past length n. Preserve capacity. `vector_clear(edit xs)?` removes all items. |
| `vector_swap_remove(edit xs, i)?` | Fill the hole from the end. Order may change. |
| `xs[i]`, `&xs[i]`, `xs[i].field = v` | Copy, borrow or edit a live element. Read nested owners via `r := &xs[i]` then `r[j]`. End loans before a structural edit. |

`Vector<T>` aliases `buffer<T>`. Pass indices, lengths and extra capacities directly. Reserve known counts once. Precheck all indices for atomic swaps. `vector_push(edit xs, Row(..))?` disposes of a rejected temporary.

For a FIFO import `std/owned_deque.vive`. Initialize `Deque<T>` with `deque_init(n)?`. Use `deque_len(&q)?`, `deque_push_back(edit q, move item)?`, `deque_pop_front(edit q)?`. `deque_get(&q, i)?` lends item i in logical order. Keep a sliding sum in `private record Window q:Deque<u8> total:word`. Store the whole record in `slots<Window>`. Subtract each eviction. Precompute the next total, append, then commit. Never rescan the queue for each update.

### Maps

`names.vive`

```vive
import std/owned_hash_map.vive

fn remember(label:bytes, n:word) -> :word
  using dict:HashMap<PackedBytes,word> = map_init(0)?
  map_put_bytes(edit dict, label, word(n))?
  return map_copy_bytes(&dict, label)?
```

For arbitrary byte keys use `HashMap<PackedBytes,V>`. `map_put_bytes(edit m, label, move value)?` copies the key including embedded zeroes. It returns the value on refusal. On a hit `map_remove_bytes(edit m, edit label)?` removes the key and transfers V.

For a **borrowed** lookup with `m:&HashMap<PackedBytes,V>` use `invoke map_get_bytes m key resident ?`. The result lends `&V` from m. If V owns a buffer field, `return resident.data[..]` can lend `u8[]@m`. Use `bytes@src` for a window of an incoming byte view.

Use `m.len()` or `map_len(&m)?` for size. Fields are private.

| Call | Behavior |
| --- | --- |
| `map_insert(edit m, move k, move v)?` | 1 if inserted, 0 if already present. A duplicate consumes the offer and **keeps the old value**. |
| `map_put(edit m, move k, move v)?` | Insert or replace. Both operands are returned on refusal. |
| `map_get(&m, &k)?` | Borrow `&V` from m. Missing key refuses. |
| `map_copy(&m, &k)?` | Return an independent V when copyable. Missing key refuses. |
| `map_remove(edit m, edit k)?` | Remove and return V. `map_take_entry` also returns the stored key. Use a local query key. |
| `map_get_or_insert(edit m, move k, default_value)?` | Return the existing copyable value or insert and return the default. |
| `map_intern(edit ids, move k)?` | Dense zero-based IDs if only interning from empty. |
| `map_intern_row(edit ids, move k, edit rows, move initial)?` | Dense IDs in an append-only index over a vector. Keep existing or prefilled rows, append `initial` when needed. Success consumes both offers and refusal returns them. |

Use a local or `val k` for `&k`. Release resident loans before editing. One lookup can edit the **proposal** or the **resident**.

`prices.vive`

```vive
import std/owned_hash_map.vive

private record LowerOnly

private fn lower(old:&word, edit offer:word)
  let previous:word
  dup previous old
  guard offer <= previous

bind map_merge_values<LowerOnly,word> lower

fn quote(edit market:HashMap<word,word>, id price:word)
  map_merge<LowerOnly,word,word>(edit market, word(id), word(price))?

fn best(next:word) -> :word
  using market:HashMap<word,word> = map_init(0)?
  id := 7
  quote(edit market, id, 100)?
  if !try quote(edit market, id, next)
    guard next > 100
  return map_copy(&market, &id)?
```

`map_merge<P,K,V>` inserts on a miss. Bind `map_merge_values<P,V>` for hits. **Omit K** because only values reach the handler. For counters add there with one lookup. Success replaces the resident. Refusal preserves it and returns the key and **current** proposal. `best(80)` gives 80, `best(120)` 100.

`map_edit` returns 0 on miss and 1 on completed hit. A refusing handler keeps prior edits. For longer exclusive access `map_open` transfers the map into a ticket and extracts the value. `map_close` consumes both to restore the map. Dropping the ticket abandons the other entries.

### Bind a policy in the module that owns its type

`replace.vive`

```vive
import std/owned_hash_map.vive

private record Change target:word derive copy forget

private fn replace(edit resident:word, edit previous:word, edit request:Change)
  previous = resident
  resident = request.target

bind map_edit_value<Change,word,word> replace

fn replace_existing(edit m:HashMap<word,word>, val key:word, target:word) -> hit old:word
  request := Change(target)
  previous := 0
  found := map_edit(edit m, edit key, edit previous, edit request)?
  return found previous

fn lookup(id:word) -> present previous current:word
  using m:HashMap<word,word> = map_init(0)?
  map_put(edit m, 9, 20)?
  h p := replace_existing(edit m, id, 11)?
  k := 9
  return h, p, map_copy(&m, &k)?
```

Bind `map_edit_value<Args,State,Value>` to a nominal Args **defined here**. An importer cannot bind to `word`. Edit **resident, state, arguments** in order. `lookup(9)` returns `1,20,11`, a miss `0,0,20`. Guard before editing to preserve the resident on refusal.

### Query an ordered index

`timeline.vive`

```vive
import std/btree.vive

fn latest<V>(events:&BTreeMap<word,V>, val t:word) -> item:&V@events
  pair := btree_bound(edit events, &t, 0, 1)?
  return &pair.value

fn find(t:word) -> :word
  using events:BTreeMap<word,word> = btree_init(2)?
  btree_try_insert(edit events, word(9), word(32))?
  btree_try_insert(edit events, word(3), word(12))?
  found := latest(&events, t)?
  let value:word
  dup value found
  return value
```

`btree_try_insert` refuses duplicates and returns both offers on refusal. `btree_bound(tree, query, exclusive, reverse)` lends the nearest pair. Nonzero flags exclude equality and search downward respectively. Here 8 selects key 3, 9 selects itself, 2 refuses. To remove an entry, copy `k := pair.key`, end the loan, bind `entry := btree_remove_entry(edit tree, &k)?`, then `unpack entry key value`.

## 10. Share a contract without hiding effects

### Forward inputs by name

`routes.vive`

```vive
import std/strided_range.vive
places: word
signature Run origin count stride
signature Runs ..source:Run ..target:Run
struct Stats reads writes:word=0 peak:word=2

private fn blocks(..Runs, width:word=8) -> reads writes
  return affine_slot_count(..source, width)?, affine_slot_count(..target, width)?

fn measure(edit history:slots<Stats>, i, ..Runs)
  edit history[i] as ..row ?
    blocks(..)?
    peak .= max(reads writes)

fn compare(start count stride) -> a b high
  using history:slots<Stats> = ..0
  slots.reserve history 1 ?
  row := Stats()
  slots.put history 0 row ?
  measure(edit history, 0, start count stride, 0 count 1)?
  return history[0].reads history[0].writes history[0].peak
```

Defaults must fit known integer types. `Stats()` uses them, `Stats(reads: 4)` overrides one. `..` prefers visible names, `..0` zeroes even peak. After skipping a field, name later fields in order.

A private record can publish its empty value with `derive zero`. A caller can use it inside other records, including through an imported type alias.

```vive
# index.vive
private mobile record Index<T> rows:slots<T> mask:word derive zero(mask: word.max)
fn index_mask<T>(index:&Index<T>) -> :word = index.mask

# cache.vive
imports index
private mobile record Cache index:Index<word> hits:word
fn initial_mask() -> :word
  using cache:Cache = ..0
  return index_mask(&cache.index)?
```

Here `cache.hits` starts at zero, `rows` starts empty and `initial_mask()` returns `word.max`. The declaring module checks the constructor and keeps the fields private. Named overrides are integer literals or integer constants, in field order and within range. The remaining fields each use their own `..0`. Explicit `Index(...)` construction uses the usual field defaults. Array fills require copyable elements.

Groups flatten in declaration order. Use `source.origin` for one input, `..source` for all three. `blocks(..)?` forwards matching names, defaults width to 8 and binds **both results by name** to open fields. `x .= f(y)?` passes the old value first, evaluates the destination once and skips the write if the call refuses. Vacancy refuses before the edit body. In `edit store[i] as row(field) -> x:word?`, `return` ends the edit body. Writes survive refusal.

`affine_slot_count(origin,count,stride,width)?` counts distinct aligned width-byte blocks visited. Stride carries signed bits. Empty runs give zero. Otherwise require positive width and representable addresses. `compare(7,9,2)` yields `3,2,3`. `byte_rows_envelope(width,count,stride)?` gives the first row's offset and enclosing size including gaps and final row.

| Context | Meaning of the range |
| --- | --- |
| `f(..)?` | Match local inputs by the callee's names and modes. In a frame invocation fill matching slots too. |
| `f(a, .., z)?` | Fill the middle gap. Use the comma after bare `..` before a positional value. |
| `f(..row .., n: limit)?` | Prefer matching fields, fall back to caller names, override n explicitly. |
| `f(..0)?`, `return ..0` | Repeat a checked literal for the missing inputs or results. Different from defaults. |
| `signature Pair(edit a b:word)` | Use `..Pair` in a longer input list. Modes and order travel together. |
| `signature Read(x:word) -> :word` | Reuse the whole contract with `fn peek: Read = x`. |
| `lo hi := ..r` | Copy same-named fields, independently of field order. |
| `a b c := each [x y z] * 2` | Evaluate the whole expression once for each destination in order. |

Trailing ordinary or `val` integer groups allow defaults in parentheses. In `fn f(x:word, a b:u8=1)` omit either trailing suffix. `f(..)` prefers a matching name to the default. In `-> kind:word, width flags:word=0` omit the last result **group** together. Frame callers supply every slot. `each [x y] + each [p q]` pairs equal-length columns. Earlier effects survive refusal.

Call `fn Run_size(r:Run) -> :word` as `r.size()?`. `all [a b c].size()? >= n` and `any [a b c].flag` stop when decided. A reached method can refuse.

### Specialize an algorithm by type

Write `fn first<T>(rows:T[]) -> item:&T@rows`. Infer types from inputs and destinations or use `f<T,U>(...)?`. Request key, order or floating operations with `T:key`, `T:ord` or `T:float`. Test each specialization.

`weight.vive`

```vive
interface Weight
  type Item
  fn cost(self:&Self, x:Item) -> :word

struct Rate factor:word
struct Fixed price:word

private fn bill(r:&Rate, x:word) -> :word = r.factor * x
private fn flat(f:&Fixed, x:word) -> :word = f.price

impl Weight for Rate
  type Item = word
  cost = bill
impl Weight for Fixed
  type Item = word
  cost = flat

private dynamic Plan = Weight<word>
  Metered:Rate
  Flat:Fixed

private fn twice<P>(policy:&P, val a b:word) -> :word
  return Weight.cost(policy, a)? + Weight.cost(policy, b)?

fn total(mode n:word) -> :word
  let plan:Plan
  if mode
    plan = Metered(Rate(2))
  else
    plan = Flat(Fixed(3))
  using plan
  return twice(&plan, n, 1)?
```

The receiver is `Self` or `&Self` with its declared mode. `twice(&rate, a, b)?` selects an implementation statically. `Plan` limits runtime selection to two cases with `Item = word`.

An open host table can share a receiver across its methods. In the following contract `source` defaults to `&Self`. The returned slice borrows from `source` for its full lifetime. This also works for shared reference results and aliases. [Open receiver contracts](../surface/spec/SPEC.md#choosing-a-dynamic-implementation)

```vive
dynamic Catalog source
  labels id:word -> names:bytes[]
  count -> n:word
```

An unconstrained `T` does not support arbitrary integer arithmetic. `T:ord` promises ordering. Generate a concrete implementation for each supported width.

`widths.vive`

```vive
struct Range<T> lo hi:T
interface Extent
  type Width
  fn length(self:&Self) -> :Width

static for T in [u8 u16 u32 word]
  private fn length_{T}(r:&Range<T>) -> :T = r.hi - r.lo
  impl Extent for Range<T>
    type Width = T
    length = length_{T}

fn bytes_between(a b:u8) -> :word
  r := Range<u8>(a, b)
  return Extent.length(&r)?
```

Each instance subtracts at its own width. `bytes_between(8,3)` refuses. For representation-independent operations like lending a field, bind one generic procedure with `impl<T> Reader for Boxed<T>`.

### Capture a local operation

`counter.vive`

```vive
module counter;

pub fn count(start:word, delta:word) -> value:word {
    let n:word = start;
    let add = fn(x:word) -> next:word {
        n = n + x;
        return n;
    };
    let first = add(delta)?;
    return add(first)?;
}
```

This **braced logical** closure captures the place n. Inputs 2 and 3 give 5 and 10. Moving a capture vacates it across calls. Keep captures within their backing lifetime.

## 11. Generate repeated code from one source

Fragments generate statements, families generate declarations. Tabulation precomputes values.

### Codes and lookup tables

`operations.vive`

```vive
codes Status = New Active=3 Done
codes Op lookup parse_op by text columns text:bytes weight:u16
  Read "r" 2
  Flush "flush" 8
  Write "w" 5

fn cost(src:bytes) -> :word
  op := parse_op(src)?
  return Op_weight[op]

fn allowed(state:word) -> :word
  match state as Status
    New => return Op::Read.mask
    Active => return maskof(Op, Read, Write, Flush)
    Done => return 0
    _ => fail
```

Status uses 0, 3, 4. Op is dense from zero. Integer columns require `u8 u16 u32 u64`. **Use `u64` for a word column.** `Op::Flush.weight` is 8. `Op_weight[i]` refuses outside the table. For `if try`, bind `n := Op.len` first. `tag in Status::*` tests membership, `tag in Status::[New Done]` a subset. `codes: Status` allows `::Done`, `codes: Status::*` bare members. Codes below 64 have mask `1 << code`. `maskof(Op, Read, Write: writable)` selects Read and conditionally Write. `nameof(Status, tag)` returns bytes and refuses gaps. For shared column values use e.g. `(Scan Poll) ("task-" ..) 4`.

`palette.vive`

```vive
static table Gains
  red 3, green 17, blue 9
struct Color ..Gains:u8

fn tone(i:u8) -> :Color
  tabulate 16
  static expand channel gain in Gains
    channel := u8(word(i) * gain)
  return Color(..)

fn rgb(i:word) -> :word
  p := tone(u8(i))?
  return (word(p.red) << 16) | (word(p.green) << 8) | word(p.blue)
```

`..Gains:u8` declares fields in row order, fixing C layout. The rows initialize locals. Use `p.{field}` inside `static for field in Color` or `static for (field, index) in Color`.

A static row can also supply an infix operator. For example, `static for op n in [+% 1, *% 2]` with the body `x op= n` adds 1 and then doubles `x`, wrapping both results. Within an expression, `op` has the precedence of the substituted operator.

`tabulate N` precomputes `0..N`. All must succeed. Others run the body. `rgb(15)` gives `0x2dff87`. Input 16 refuses at green. Tabulate integers, Booleans or copyable products. Use `tabulate Op.len` for dense ordinals.

### Fragments and families

`lanes.vive`

```vive
fragment Clamp(dst, input:word, ceiling:word) local ..
  capped := min(input, ceiling)
  dst = capped

static table Widths
  small 4, large 8

static table Limits =
  static for size bits in Widths
    static let mask = (1 << bits) - 1
    (size, mask)

family Caps(rows)
  static for size limit in rows
    fn cap_{size}(n:word) -> result:word
      expand Clamp(result, n, limit)

instantiate Caps(Limits)

fn both(n:word) -> low high:word
  return cap_small(n)?, cap_large(n)?
```

Input 40 yields 15 and 40. Test one instance first.

- An untyped fragment parameter substitutes syntax at each use. Parenthesize compound expressions. Effects can repeat. `input:expr` captures once with inferred type, `input:word` as a word. Use `local ..` for simple assignment targets, declarations and loop binders. Any name the caller needs should be a parameter. List a private name explicitly if only a call writes it. A private place can share a field name, as in `width = row.width`. [Private names](../surface/SYNTAX.md#share-acquisition-and-cleanup)
- A line containing `..body` inserts the block indented under `expand`. Place cleanup around that block only after accounting for its return, refusal and loop exits. `expand Foo(..)` and `instantiate Bar(..)` can forward matching template arguments. Parenthesize a mixed parameter list such as `(base:word, delta:u8)` to pass it as one text argument. [Mixed input lists](../surface/SYNTAX.md#pass-a-mixed-input-list-through-a-template)
- Write `let a:word[4] = .(static for i in ..4 => base + i)` to initialize a fixed array in order. A byte table can use `let rows:bytes[] = [static for i in ..4 => data[i,1]]`. Use `v{i}` to name an earlier binding. Each expression runs once per selected row, up to the first refusal.
- `static for i in ..4` gives each iteration a scope. Use `lane{i}`, `{(4 * i)}` or `row.{field}`. Keep shifts outside braces. Compute a mask with `static let`. `static expand` emits into one scope. Give generated locals distinct names to use afterward.
- A declaration loop can iterate explicit rows, a table or codes. Use `static if`, `static else`, `static let` for compile-time selection and calculation. `instantiate Family(word)` generates declarations. `defaults ..Family word checked` imports shared declarations and sets arithmetic for subsequent procedures. Omit `checked` to use the family's leading `defaults` declaration.
- `namespace wire` makes `fn read` public as `wire_read`. Bare `namespace` resets it. Importers select `calls wire: read write`. Independently, `namespace types Cloud` prefixes subsequent types and codes once per file. Use `Point` locally. Importers use `CloudPoint` or select `types Cloud: Point`.

## 12. Write a native command and join work

### Give the program access to the host

Select dependencies and grant native providers separately. This POSIX command copies a file to stdout with one reusable buffer.

`show/vive.toml`

```toml
[package]
name = "show"
version = "1"

[dependencies]
std = { modules = ["os"] }

[native]
trust = ["std@1/os.vive"]

[bin]
show = "main"
```

`show/lib.vive`

```vive
private fn pump(edit src dst:Stream)
  let buf:u8[1024] = ..0
  while 1
    invoke os_read(src, edit buf[..], n, err) ?
    if n == 0 return
    invoke os_write_all(dst, buf[..n], err) ?
    drop n

private fn display(edit src:Stream)
  invoke os_stdout dst err ?
  if !try pump(edit src, edit dst)
    invoke os_close dst err either
    fail
  invoke os_close dst err ?

fn main()
  invoke os_arg 1 path err ?
  using path
  invoke os_open path 0 src err ?
  if !try display(edit src)
    invoke os_close src err either
    fail
  invoke os_close src err ?
```

`./vive run show -- show/lib.vive` prints the source and exits 0. Missing argument or file exits 1. `os_arg(0)` is the executable name. `os_arg(1)` returns a buffer of bytes. `os_open` borrows it.

`os_close` **consumes a Stream on both exits**. Never retry a failed close. Settle other handles while preserving the original failure. To carry an errno, declare a refusal word and bind the provider’s final error slot.

| Operation | Important boundary |
| --- | --- |
| `os_open(path, mode)?` | 0 read existing, 1 read/write or create, 2 truncate or create, 3 exclusive create, 4 append, 5 directory. Embedded NUL in a path refuses. |
| `os_read`, `os_write` | One possibly short transfer. Reading zero into a nonempty view means EOF. |
| `os_read_full`, `os_write_all` | Loop over short transfers. Read may end short at EOF. Errors can follow partial effects. The `_at` forms take a buffer offset and count, leaving file positioning to the stream. |
| `os_stdout()`, `os_stdin()`, `os_stderr()` | Obtain an owned duplicate that the program closes. |
| `os_sync`, `os_sync_parent` | File synchronization and directory synchronization are separate operations. |
| `format_decimal(n)?` in `std/format.vive` | Returns owned bytes. Use `using digits := format_decimal(n)?` and write the populated view. |

### Run two checked workers

`workers.vive`

```vive
places: word

private fn square(n) -> value = n * n

fn norm(a b) =>
  parallel square(a, x) | square(b, y) ?
  return x + y
```

Include destinations in the frames. Both calls join before x and y are read. `norm(3,4)` returns 25. Measure launch and join costs natively.

For workers returning success or error owners, `parallel left(a, x, e) | right(b, y, f) -> both, first, second, neither, unstarted` delivers `(x,y)`, `(x,f)`, `(e,y)`, `(e,f)` or the **original jobs** `(a,b)` to those labels respectively. A worker returning its input on refusal uses that slot once, e.g. `left(a, x)` for `take a:owner -> x:word ! a`. In a logical body indent `first:` and subsequent statements at the same level. Use `?` only when all paths meet the caller’s contract.

**Pass incoming views** to `parallel`. Local windows aren’t mobile. Split with `both(src[..cut], src[cut..])?`, then launch inside `fn both(a b:bytes)`. Repeat incoming immutable `bytes` freely. Give repeated scalar inputs distinct slots and edits or transfers disjoint storage. Private types need `mobile` for transfer, `derive share` for shared loans and compatible fields. Check provider thread safety. Cancellation cannot undo writes.

## 13. Write braced value functions

Start with **`module name;`**, then imports. Use `pub` for names callers need. A value function starts with its name, **without `fn`**. Its result type follows `->` directly. Ordinary helper calls have no trailing `?`.

`squares.vive`

```vive
module squares;

pub domain Count = 0..10;
pub domain Total = 0..385;

square(n:Count) -> Total {
    x := Total(n);
    return x * x;
}

pub squares(n:Count) -> Total {
    acc:Total := 0;
    for i in ..n {
        acc = acc + square(i + 1);
    }
    return acc;
}
```

```sh
./surface/vive check squares.vive
./surface/vive run squares.vive --entry squares --inputs '[10]'
```

Expect `{"status":"ok","value":385}`. Input 11 prints `{"status":"trap"}` and exits 1. If `check` reports `"core_admission":"not-run"`, run or build to exercise admission. Supply scalar inputs as a JSON array in order. Integers outside ±(2⁵³−1) use decimal strings, e.g. `'["18446744073709551615"]'`, on input and output.

### Size the domain for the largest intermediate

- `domain N = low..high;` has inclusive 64-bit bounds, signed if low is negative. **Declare `domain Word = 0..18446744073709551615;` to use Word here.**
- Distinct domain declarations create distinct types even with equal bounds. `type Price = Amount;` aliases Amount. Convert with `Target(expr)`. Arithmetic, input or conversion outside the domain traps. Untyped literals inherit the domain of other operands or the destination.
- Widen before arithmetic and narrow once, e.g. `Out(Wide(x) * Wide(rate) / scale)`. Size Wide for the product plus any rounding bias. Dividing first can change the result.
- Here `i < n`, so `i + 1` fits Count. `Total(n * n)` would trap at n=4 before conversion. At n=0 the loop is empty. At n=10 the last term is 100 and the sum fits exactly.
- `+`, `-`, `*`, `/`, `%`, `<<`, `>>` check the result. Signed division truncates toward zero. `&`, `^`, `|` operate on bits. For the full unsigned domain, `+%`, `-%` and `*%` explicitly wrap. A condition is `Bool`, so use `if n != 0 { ... }`. `!`, `&&`, `||` operate on Booleans.
- Write `x := expr;` or `x:T := expr;` to introduce a binding and `x = expr;` to change it. Give ambiguous literals a type. Use `if ... { ... } else { ... }`, `while ... { ... }`, `for i in 0..n { ... }`, `break;`, `continue;` and `return expr;`. A count loop evaluates its end once. Use a while loop for a nonzero starting position. Terminate bindings, assignments and returns with semicolons.

### A refused operation, a tagged error and a trap are different

`fractions.vive`

```vive
module fractions;
pub domain N = 0..100;
pub domain Code = 0..1;

quotient(a:N, b:N) -> Result[N,Code] {
    if b == 0 { return Err(0); }
    return Ok(a / b);
}

pub step(a:N, b:N) -> Result[N,Code] {
    q := quotient(a, b)?;
    if q == 100 { return Err(1); }
    return Ok(q + 1);
}

pub display(a:N, b:N) -> N {
    return match step(a, b) {
        Ok(v) => v;
        Err(e) => N(e);
    };
}
```

A `Result[T,E]` is an ordinary value, either `Ok(t)` or `Err(e)`. Its `?` binds T or returns the error. It **does not catch** arithmetic traps. Check the divisor first to return a tagged error on zero. `display(20,0)` handles `Err(0)` and succeeds with 0.

- `v := get(k)?;` forwards the matching error. Use a match to translate different error types.
- `Ok(v) := get(k) else { return fallback; }` binds v on success. Its other block must leave that path.
- `match get(k) { Ok(v) => { return v; } Err(e) => { return map_error(e); } }` is a statement. For a **match expression** use `name := match ... { Tag(v) => expr; ... };` or `return match ... { ... };`. Only the selected arm evaluates. Cover the possible alternatives and keep the result types consistent.

### Products, choices and helpers

`choices.vive`

```vive
module choices;
domain N = 0..99;
record Pair { low:N; high:N; }
sum Choice { Empty, Both(Pair) }

ordered(a:N, b:N) -> Choice {
    if a > b { return Empty(); }
    return Both(Pair(a, b));
}

pub distance(a:N, b:N) -> N {
    match ordered(a, b) {
        Empty => { return 0; }
        Both(pair) => {
            (lo, hi) := pair;
            return hi - lo;
        }
    }
}
```

Use field order. Read `pair.low`, assign `pair.low = value;` or unpack `(lo, _) := pair;`. A one-field pattern needs a trailing comma. Disambiguate with `chosen:Choice := Choice.Both(Pair(a,b));`. Scalar generics take square brackets, e.g. `larger[T](a:T,b:T)->T { if a>b { return a; } return b; }`. All its numeric arguments must have the same domain. To specialize a predicate, give at least one operand a concrete type.

## 14. Borrow data and bind operations in value modules

### Return a tagged error for a bad read

`wire.vive`

```vive
module wire;
pub domain Word = 0..18446744073709551615;
pub domain Error = 0..1;
domain Byte = 0..255;

pub pair(view data:Bytes, start:Word) -> Result[Word,Error] {
    n := Word(data.len);
    if start > n || n - start < 2 { return Err(1); }
    return Ok((Word(data[start]) << 8) | Word(data[start + 1]));
}

pub read_or_zero(view data:Bytes, start:Word) -> Word {
    Ok(value) := pair(data, start) else { return 0; }
    return value;
}

pub flip(edit data:Bytes) -> Word {
    n := Word(data.len);
    for i in ..n {
        data[i] = Byte(data[i]) ^ 255;
    }
    return n;
}
```

- Declare `view data:Bytes`, `edit data:Bytes` or `view data:Words`. Pass `data` directly. The declaration controls access. `Word(data[i])` checks the index and that one element against Word. `Count(data.len)` checks the length against Count.
- `start + 2 > n` can trap at the largest start. Test `start > n || n - start < 2` first. Only the needed Boolean operand runs. Validate before narrowing or indexing if a bad input must yield Err.
- `data[first..past]` borrows up to the exclusive end through the call. A bad window can trap before the callee returns Err. Keep the descriptor live on both exits. Earlier stores can survive failure.
- `./surface/vive run` accepts scalar entries. For a tagged or borrowed entry, use a scalar wrapper, a package client or an export. For this file try `$V opt inspect wire.vive read_or_zero --emit reference -- hex:1234 0` for 4660. `./surface/vive emit-core-export wire.vive --entry pair --output pair_core.vive` writes callable Core source. Check it with `$V check pair_core.vive`.

### Import a nominal type with its operations

`ledger/units.vive`

```vive
module units;
pub domain Volume = 0..1000;
pub twice(v:Volume) -> Volume { return v * 2; }
```

`ledger/use.vive`

```vive
module client;
import units as u;
pub adjusted(raw:u.Volume) -> u.Volume {
    if raw > 500 { return 1000; }
    return u.twice(raw);
}
```

`./surface/vive run ledger/use.vive --entry adjusted --inputs '[7]'` gives 14. Use the import alias. Redeclaring the same name and range in the client creates a different type.

For `import std.order as o;` copy `surface/std/order.vive` to `std/order.vive` under the entry directory. `o.min(a,b)`, `o.max(a,b)` and `o.within(x,lo,hi)` use the caller's domain. `std.le`, `std.be` and `std.words` also supply their own bodies. Other modules need `--core-library FILE` even for partial use, e.g. `std.bytes` requires `core/std/byte_order.vive` and `std.vector` requires `core/std/vector_transfer.vive`. Packages select from the separate typed library.

### Match an opaque resource to its finalizer

`permit/provider.vive`

```vive
resource Permit number:word

fn create_permit(val n:word) -> permit:Permit ! code:word
  if n == 0 fail 1
  return Permit(n)

fn close_permit(take permit:Permit) -> done:word ! code:word
  unpack permit n
  if n == 2 fail 2
  return 0
```

`permit/client.vive`

```vive
module client;
domain Number = 0..9;
domain Code = 0..3;
resource Permit using close;
open(n:Number)->Result[Permit,Code] = create_permit;
close(take permit:Permit)->Result[Code,Code] = close_permit;

work(n:Number, abort:Bool)->Result[Number,Code] {
    using keep permit := open(n);
    if abort { return Err(3); }
    done := close(permit)?;
    return Ok(n);
}

pub report(n:Number, abort:Bool)->Code {
    return match work(n,abort) {
        Ok(_) => 0;
        Err(e) => e;
    };
}
```

```sh
./surface/vive run permit/client.vive --core-library permit/provider.vive --entry report --inputs '[2,true]'
```

The result is 3. `open` calls `create_permit`. Success obligates the caller to consume the permit. `close(permit)?` consumes it on either exit and propagates an error. On abort the binding runs cleanup.

| Inputs | Result with `using keep` | With `using replace` |
| --- | --- | --- |
| 0, true | 1, acquisition failed | 1 |
| 1, false | 0, completed | 0 |
| 2, false | 2, explicit close failed | 2 |
| 2, true | 3, original error retained | 2, cleanup error replaces it |

In a **value function**, bind a Result directly with `using keep h := acquire(args);` or `using replace h := acquire(args);`. Ordinary failure unwinds marked live owners newest first. On success consume or transfer each owner. Pass its name to a `take` formal. Logical `using on fail` and `move` apply elsewhere. A finalizer must consume on both exits with matching errors. Handle returned custody explicitly.

### Give validated data a type

Restrict construction to the validating module. An anchor requires the **same input**. Equal contents in other storage are insufficient.

`validated.vive`

```vive
module validated;

pub record Body anchored bytes { data:bytes; }

pub fn verify(src:bytes) -> body:Body@src {
    guard src.len >= 2, src[0] == 1;
    count = src[1];
    guard count == src.len - 2;
    let payload:bytes;
    bytes.window(payload, src, 2, count)?;
    pack(body, payload);
}

pub fn extract(src:bytes, take body:Body@src) -> part:bytes@src {
    unpack(body, part);
}

pub fn length(src:bytes) -> n:word {
    invoke verify(src, checked)?;
    invoke extract(src, checked, part)?;
    return part.len;
}
```

This form uses `pub fn`, braces and semicolons with logical places. `verify` issues a Body only for a complete version-1 frame. `pack` and `unpack` transfer a descriptor and preserve its origin. Finish using it before modifying or freeing the source. Taking the address of an owned field of a **local** aggregate would instead borrow the local.

**Primitives take slots or literals.** Write `size = end - start;` then `bytes.window(out, src, start, size)?;` to avoid “unknown slot 'end-start'”. Update braced logical places with `n = n + 1;`. For a bounded value function, guard its entry bounds, then `invoke bounded(x, result)?;`.

`ref<T>@a|b` lists **possible** lenders. Keep both live. For two **required** roots declare `private record Side anchored bytes length:word` and `private record Pair paired left right left right:Side`. The first pair names roles, the second declares fields. Pack `x:Side@a` and `y:Side@b`, then `pack pos x y` for `pos:Pair@a&b`. Pass both roots in order as bare slots. `anchored Store via file` ties a receipt to one field of a specific store. An anchor identifies storage. Validate the contents before packing receipts.

## 15. Read or write a physical Core procedure

Choose physical Core for exact slots and continuations. Logical wrappers can share the file. Specify overflow and failure behavior with instructions.

`charge.vive`

```vive
private proc multiply in n:word rate:word cost?:word ok = cost err =
  locals hi:word
  mulhi hi n rate
  eq hi 0 ?
  mul cost n rate
  return ok
end

proc budget in units:word rate:word credit:word left?:word ok = left err =
  locals cost:word
  call multiply units rate cost ?
  le cost credit ?
  sub left credit cost
  return ok
end

fn available(units rate credit:word) -> :word
  return budget(units, rate, credit)?
```

At `4 3 19`, `budget` returns 7. At `4 3 9` it refuses. A nonzero high product refuses before charging. Plain physical `mul`, `sub` and `add` on words wrap. Logical `*`, `-` and `+` normally check overflow. A correct low-level translation must preserve the checks required by the original algorithm.

| Piece | Meaning |
| --- | --- |
| `proc f in ... ok ... err ...` | Physical procedure and exact exit states. Finish with `end` on its own line. |
| `x:word`, `val x:word`, `dst?:word` | Live place, detached value input, vacant slot. Here `?` goes **after** the name. |
| `ok = dst err =` | Keep all live entry places on both exits. Also publish dst on success. |
| `ok result err source` | Explicit lists of live boundary places. Omitted places must be vacant. `-` denotes none. |
| `locals a:word item:owner` | Declare vacant scratch slots. Ordinary disposable scalar locals may remain at return. |
| `set n 0`, `add n n 1` | Destination first for scalar instructions. Operands are slots or literals. |
| `lt a b ?`, `eq a b else done` | Continue if true. Otherwise refuse or go to a named label. |
| `select.lt out a b x y` | Copy x if a < b, otherwise y. Both must be live. Also `select.eq` and `select.le`. |
| `select.nz step reverse back front` | Set `step` to `back` for a nonzero flag and `front` for zero. Both words must be live. |
| `jump again`, `again:` | Unconditional jump and label in a physical `proc`. In a logical `fn` use `goto again`. |
| `call f a b out -> hit miss` | Supply every frame position. Branch with the selected set of live places. |
| `move source dest` | **Source first**. Transfer into a vacant slot, leaving the source vacant. |
| `return ok`, `return err` | Publish an exit. A `fault` is abrupt and separate from either ordinary result. |

An `=` mask specifies **liveness**. Values can change. Keep success-only slots vacant through the last possible refusal.

- `bytes.len n src` counts octets. `bytes.load x src i ?` and `bytes.store dst i x ?` access one. `bytes.read x src i u32be ?` and `bytes.write dst i u32be x ?` take a byte offset and codec (§6). A field store checks length and value before writing.
- `owner.new data n ?` allocates n words. `owner.store data i x ?` writes a word. Read with `owner.load x data i ?` or `ref.load x loan i ?` on a shared reference. `drop data` disposes of a live owner.

`transfer.vive`

```vive
proc inspect_first in data:owner value?:word ok value err data
  owner.load value data 0 ?
  drop data
  return ok
end

proc inspect_one in seed:word result?:word ok = result err =
  locals data:owner
  owner.from data seed ?
  call inspect_first data result else reclaim
  return ok
reclaim:
  drop data
  return err
end
```

Only inspection failure reaches `reclaim`. Settle different live sets before joining. Primitives also work in logical bodies. Declare their destinations before use.

`$V ssa FILE NAME` shows lowered instructions. Full machine observations can include release receipts hidden by a scalar wrapper.

## 16. Package and export a stable boundary

Export a concrete public wrapper for each specialization you promise.

### Link a C caller

`levels/vive.toml`

```toml
[package]
name = "levels"
version = "1"

[exports]
sample = "vive_sample"
peak = "vive_peak"

[dependencies]
std = { modules = ["slot_state"] }
```

`levels/lib.vive`

```vive
fn sample(src:bytes, val at:word) -> :word
  return src.u16le[at]

fn peak(edit history:slots<word>, x:word) -> :word
  expand EnsureState history 0
  history[0] = max(history[0], x)
  return history[0]
```

`levels/check.c`

```c
#include "levels.h"

int main(void) {
    const uint8_t bytes[] = {17, 1, 2};
    uint64_t out = 0;
    if (!vive_sample(bytes, sizeof bytes, 1, &out) || out != 513) return 1;
    if (vive_sample(bytes, sizeof bytes, 2, &out) || out != 513) return 2;
    vv_slot_state history = {0};
    bool ok = vive_peak(&history, out, &out)
           && vive_peak(&history, 2, &out) && out == 513;
    vv_slot_state_dispose(&history);
    return !ok;
}
```

```sh
./vive package build levels --kind static -o levels/liblevels.a --header levels/levels.h
cc -std=c11 -Icore/runtime levels/check.c levels/liblevels.a -pthread -lm -o levels/check
levels/check
```

At offset 2 out stays 513. A flat C export returns **bool**. Only true publishes fresh results, **even for slots live on both Vive exits**. Expose error data by returning status and payload as success values. To return false with data, edit a struct. Entry refusal changes nothing. Completed edits survive refusal.

Start each history with its own zeroed `vv_slot_state`. `expand EnsureState s (create()?)` constructs slot zero only when empty. Once it's occupied, use `update(edit s[0], x)?`. A shared `s:&slots<T>` takes `const vv_slot_state *`. A native fault invalidates edited handles. Dispose of the handle to release its residents and reset it.

Choose a [slot operation](../core/std/slot_state.vive) by who keeps the item on refusal.

| What the caller needs | Operation |
|---|---|
| Secure space before constructing an item | `s.state_reserve_index(i)?` checks the key and grows capacity without changing any resident. |
| Fill a vacant, reserved slot | `s.state_put(i, move item)?` returns the item on refusal. `s.state_insert(i, move item)?` drops it. |
| Grow or replace in one call | `s.state_store(i, move item)?` drops the old resident on success and returns the incoming item on refusal. |
| Edit a resident alongside its store | [`expand WithSlot s i item`](../core/design/packages.md#keep-private-state-between-c-or-c-calls) restores edits on fall-through and propagated refusal. Keep slot `i` vacant and handle the item yourself on any explicit exit. |

For a fresh item, `s.state_store(i, create()?)?` takes care of disposal on refusal. For a named item that comes back on refusal, indent the transfer under `using on fail item`. This ends the handler before a later call can fail with `item` already moved. For dense rows, see [resizing and replacing a vector or small buffer](../core/std/owned-vector.md).

Match headers and runtime (`vive/runtime` in a wheel). Keep writes disjoint. **Never copy or guess an owner’s representation.** End loans before editing, moving or releasing owners. Dispose before unloading.

- A `bytes` input takes a pointer and byte count. A `bytes@src` output takes `vv_bytes *`, with `data` and `len` fields. For a `struct Row id:word`, pass `view<Row>` as `const vv_obj_Row *` and an element count. Access `field_id` or `f0`. A typed slice result uses `vv_slice`.
- Export an owned `record Image` or `private mobile record Image`. Start with `vv_owned_Image x = {0};`. Pass `&x` to create or edit, `vv_borrow_Image(&x)` to read. Release a live value with `x.drop(&x.value); x.drop = NULL;`. A vacant carrier has no drop function.
- In C++17 and later, define `VIVE_CPP_NAMES` before the package header for type aliases such as `vive::types::Row` and scoped enums such as `vive::codes::Color` from `codes Color c`.
- In C++20 define `VIVE_CPP_SPANS` before the header. Call `vive::borrowed::vive_sample(bytes, 1, &out)` with an array or span. `vive::slot_state` owns a store, `vv_val_Image` an inline record. Both support move and reset.

### Package decisions

- Set `sources = ["a.vive", "b.vive"]` under `[package]` when the sources differ from the default `lib.vive`. Use `import helper.vive` for relative file imports. Keep implementation helpers `private`. Two public names from different files can conflict.
- Under `[dependencies]`, write `codec = { path = "../codec", version = "1" }` for a local package. Use `std = { modules = ["ascii", "owned_vector"] }` for installed modules. Use `./vive deps DIR` to see the selections, `./vive lock DIR` to record them and `./vive check DIR --locked` to check against them. A lock does not freeze edits in local sources.
- Under `[exports]` map entries to distinct ASCII C identifiers starting with `vive_`. For grouped `[[exports]]` set `prefix = "vive_codec_"` and `procedures = ["read", "write"]`.
- `[[module]]` separates interface and implementations. Quote dotted member names in `[exports]` as below.
- `./vive build DIR --kind shared -o FILE --header HEADER` builds a shared library. `./vive package emit DIR -o OUTDIR` stages C. Build with the listed units and runtime.
- For **braced values**, `./surface/vive build FILE --entry f --inputs '[7]' --output PROGRAM` fixes inputs. On Linux `./surface/vive build-lib FILE --entry f --export-name vive_f --output NEWDIR` accepts runtime arguments. For one scalar, `struct vive_f_result r = vive_f(7);` gives `r.out_v0` if `r.ok`.
- `./surface/vive emit-core-export FILE --entry f --output lowered.vive` writes `surface_export`. `core/.lake/build/bin/nativeC export lowered.vive surface_export vive_f` prints C.
- `core/.lake/build/bin/nativeC bind-rust sizes.vive ffi pages vive_pages` emits C and Rust. Link the compiled `ffi/vive_pages.c` (`-Icore/runtime`). In Rust use `include!("ffi/vive_pages.rs");`. `evaluate(123,10)` gives `Some(13)`, division by zero `None`.

### Let Surface choose how to handle a Core refusal

`ratio/vive.toml`

```toml
[package]
name = "rates"
version = "1"

[[module]]
name = "rate"
interface = "interface.vive"
surface = ["policy.vive"]
core = ["divide.vive"]

[exports]
"rate.bounded" = "vive_rate"
```

`ratio/interface.vive`

```vive
module rate;
pub domain Word = 0..18446744073709551615;
sum Division { Quotient(Word), Invalid }
divide(n:Word, d:Word) -> Division
    exits ok(q) = Quotient(q), err() = Invalid;
pub bounded(n:Word, d:Word, cap:Word) -> Word;
```

`ratio/divide.vive`

```vive
implements divide in n d q?
  locals r:word
  divmod q r n d ?
  return ok
end
```

`ratio/policy.vive`

```vive
module rate;
implements bounded(n, d, cap) {
    match divide(n, d) {
        Quotient(q) => {
            if q > cap { return cap; }
            return q;
        }
        Invalid => { return cap; }
    }
}
```

`./vive package run ratio --entry rate.bounded --inputs 17 4 9` returns 4. Divisor zero gives 9. The interface maps live Core exit slots to **ordinary alternatives**. Implementations inherit the types. Mark exported declarations and their public types `pub`. Use filename arrays for `core` and `surface` even for single files. Accept the full input domain here and narrow after inspection.

### Call existing C code

`foreign/vive.toml`

```toml
[package]
name = "foreign"
version = "1"

[native]
trust = ["foreign@1/lib.vive"]
headers = { "foreign@1/lib.vive" = "device.h" }

[test]
limits = "test_codes"
```

`foreign/device.h`

```c
#include <stdint.h>
static inline uint64_t device_code(uint64_t channel) {
    return channel & 15;
}

static inline uint64_t device_reader(void) {
    return (uintptr_t)device_code;
}

static inline int unpack_code(const void *src, uint64_t n, uint64_t *value) {
    if (n != 1) return -1;
    *value = *(const uint8_t *)src;
    return 0;
}
```

`foreign/lib.vive`

```vive
extern c read_code(channel:word) -> code:word = device_code value
extern c reader_address() -> addr:word = device_reader value
extern c noescape indirect(fp x:word) -> code:word = *fp(_) value
extern c noescape decode(src:bytes, n:word) -> code:word = unpack_code(data:const void*, _, out:uint64_t*) zero

fn channel(src:bytes) -> :word = decode(src, src.len)?

fn test_codes()
  guard read_code(16)? == 0
  guard read_code(19)? == 3
  fp := reader_address()?
  guard indirect(fp, 34)? == 2
  if try indirect(0, 34, unexpected) fail
  guard channel("\x00")? == 0
  if try channel("ab", value) fail
```

Run `./vive test foreign`. Grant the defining package, version and source path. Link external implementations with `--provider-object FILE`. Match the C declaration. `value` accepts zero as data, `zero` requires status zero. `nonnegative` checks signed status, `nonnull` an address. Without a return convention use Vive’s Boolean outcome and staged outputs.

Match one C hint per operand. A view with `_` passes pointer **and** length. `data:const void*` passes just the pointer. The next `_` needs a **separate word input** n. Pass `src.len`. `out:uint64_t*` supplies code. `data:` is literal for each view. For host IDs, `private record Pin dispose c unpin id:word` calls `void unpin(uint64_t)` on disposal. Construct after acquisition. Grant that file.

For indirect calls pass a trusted address first. **Parenthesize hints after `*fp`**, starting at input two. Null refuses. Match the exact C pointer type, here `uint64_t (*)(uint64_t)`.

Promise `noescape` only when borrowed addresses stay within the call, `threadsafe` only for concurrent providers. Verify on the native target.

## 17. Repair the first failing boundary

Preserve the signature, domain, effects and complexity. Rerun the failing call and a passing neighbor.

| Symptom | First thing to try |
| --- | --- |
| Missing `module`, unknown `fn`, unexpected colon or brace | Check the driver and source form in §1. A braced value file starts with `module name;`. A logical result is `-> :word` or `-> answer:word`. |
| Unknown type, unresolved numeric literal | In a value file declare the domain, convert nominal types and annotate the binding. In a logical file give the slot type or add `places: word`. |
| Unknown operation, wrong argument count | Inspect the declaration **from the caller's file**. Check imports, visibility, namespace, generic arguments and whether destinations are explicit. |
| `S_CALL`, `S_EFFECT`, read-only input | Match the formal mode. Use `val` for private work, `edit` for caller-visible mutation, `move` for a named consuming operand, `&` for a shared reference. |
| “must be vacant” | Before a call, drop a stale destination (§2). On refusal, defer a success-only write or publish on both exits. |
| “not definitely live” | Trace each incoming edge, including refusals in argument evaluation. Look for an early move, a shadowing `:=`, a zero-iteration loop or a skipped initializer. |
| Returned view lacks an origin | Name its backing input with `@input`. Keep that place live. An owned copy may be needed instead of a loan. |
| Overlapping edits, outstanding borrow | End the reference before resizing or disposal. Open disjoint sibling fields or split one view into adjacent windows. |
| Correct return type, wrong output | Inspect actual exit, tuple order, narrowing point, byte order, index units and state after refusal. Distinguish application errors from traps. |
| Works in Reference, fails to export | Specialize the entry. Check supported host types and exit masks. For a changing scalar accept a value and return the updated value explicitly. |

### Ask the compiler a small question

From the checkout root, extract and prefix example paths as shown.

<!-- vive:run -->
```sh
D=$(mktemp -d)/examples
python3 scripts/check_agent_guide.py --extract "$D"
./surface/vive signature "$D/distinct.vive" --entry 'vector_push<word>'
core/.lake/build/bin/vive inspect "$D/meter.vive" settle line:10 --shorten
./vive package calls "$D/demo" --entry test_score
./vive package signature "$D/ratio" --entry rate.bounded
```

Read both exits beside `parameters` and `frame`. The first query works on unfinished bodies and shows retention only on refusal. `inspect` lists live places and equivalent spellings. Packages expose logical calls and public module signatures. `core/.lake/build/bin/declarations --within FILE` includes private names and physical `entry`, `ok`, `err` masks.

Replace `return old` in charge with `return ??prior`. Try `./dev holes meter.vive`, then `./dev holes meter.vive --fill prior old`. Fills check together in memory. Look for `admitted:true` and zero holes. Apply the edit before building. For packages add `--project DIR`.

`$V opt probe packet.vive checksum -- hex:00024f4b` compares native C to Reference. Check `match: true` **and** the answer 154. Set `CC` to choose a compiler. Wrap unsupported results or test through a host.

`$V run mailbox.vive exchange 2 3 --deny-allocation 1` refuses the second nonempty allocation or growth request. Check cleanup of the first owner. `--max-elements N` sets the Reference allocation budget, `--fuel N` its instruction budget. Fuel exhaustion is an interpreter error.

### Verify behavior

1. Call each exported specialization with real imports.
2. Include empty, last valid and first invalid inputs. Use nonzero offsets, duplicate keys and unequal bytes to expose order.
3. Force refusal after an edit or acquisition. Inspect changed bytes, returned handles and vacant outputs. Exercise cleanup failure before promising safe retry.
4. Exercise native headers and providers. Try `./vive test DIR --sanitize address,undefined`.
5. Count hot-path allocations, copies, lookups and passes. Inspect `$V loops FILE ROOT` and measure representative inputs. `$V coverage FILE NAME` reports separate proofs. Read each `status`, `claims`, `assumptions` and `firstUnsupported`. For a rejected worker, follow the `workerSafety` path to a fault or foreign call. Framing proofs do not establish your algorithm.

### Maintain this file

Distill failures into rules and retest related examples.

<!-- vive:run -->
```sh
python3 scripts/check_agent_guide.py
```

Use `scripts/probe_agent_guide.py` on each revision for affected and displaced skills, then try unseen tasks. Keep answers outside this 25,000-token `o200k_base` guide. Optimize for correct first attempts, clear ownership and efficient algorithms.
