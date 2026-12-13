# Writing Vive

Start declarations in column 1. Indent their bodies. Design and test **both** exits. Match the compiler revision. Named blocks are complete files.

**By task.** Procedures §§2–4 · loans §5 · bytes and sequences §§6–7 · owners and collections §§8–9 · interfaces and templates §§10–11 · I/O and workers §12 · domains and exit handling §§13–14 · Core §15 · packages and C/C++ §16 · diagnostics §17.

## 1. Choose a source form and run it

Build with `./dev build` (Python 3.11+, Clang, elan’s `lake`). Run `./vive check FILE_OR_DIR`. The `vive-compiler` wheel provides `vive` without Lean. Full proof reports need a checkout.

Use `fn` for typed code, `proc` for physical slots and continuations. Export with `pub`. Add `vive.toml` for packages.

### Start with one file

`demo/lib.vive`

```vive
places: word

pub fn score(n) => n * 3 + 1

pub fn main() => score(5)?

pub fn test_score()
  guard score(0)? == 1
  guard score(5)? == 16
  if try score(word.max) fail
```

`places: word` defaults types to word. `=>` gives an expression body. `?` propagates refusal. The last test detects unexpected success.

`./vive run demo/lib.vive score 5` gives `{"status":"ok","result":16}`. Pass live inputs in order, even to `main`. Use `hex:0102` for byte or typed windows, `span:10,20` for words, `true` or `false` for bool. Booleans return 1 or 0. Loans return snapshots in input format. Zero or several results form an array. Service entries report `rows`. **Read `status`**. Refusal exits 0 and puts any payload in `error`. Check `edits` for scalars, `mutableBytes` for bytes.

### Smallest useful project

Beside `lib.vive`, declare source major `language` and your package's `version`.

`demo/vive.toml`

```toml
[package]
language = "1"
name = "scores"
version = "1"

[bin]
scores = "main"

[test]
boundaries = "test_score"
```

```sh
./vive check demo
./vive test demo
./vive run demo --entry score --inputs 5
./vive build demo
```

Tests exit 0. `./vive run demo --bin scores` **exits 16**. Public binary and test entries take no inputs. Return nothing (exit 0) or a word 0..255. Refusal or a larger value exits 1.

### Write indented blocks

Start declarations in column 1. Indent each body. Use `#` or `//` for line comments and `/* ... */` for block comments. Use `return x` to exit with a value. Omit braces, semicolons, `end` and the colon after `if`.

Beside `units.vive` (§13), `import units as u` and call `u.twice(x)?`. Use distinct aliases. Type public boundaries.

## 2. Design a procedure from its exits

A **place** is typed storage, live or vacant. Logical results follow `->` in order. Physical frames include retained inputs. Trace moved and returned owners and each loan’s backing on both exits.

| Declaration | Caller | Effect |
| --- | --- | --- |
| `x:T` | `x` | Retained. Scalars and owned storage are read-only. `view x` overrides inherited edits. Mutable views still allow writes through them. |
| `val x:word` | `x` | Callee edits its own copy. |
| `edit x:T` | `edit x` | Completed updates survive refusal. |
| `take x:T` | `move x` | Callee owns x. List x on exits returning it. |
| `x:&T` | `&item` or an existing reference | Shared borrow. The owner stays live. |
| `?out:T` in `proc` | Vacant frame slot | May sit between inputs. Exits specify liveness. |
| `-> out:T` | Bind result | Fresh on success. Add `! out` to publish on both exits. |
| `! reason:T` | Supply frame destination | Fresh on refusal. Success-only outputs stay vacant. |

`take item:T ! item` returns the item on refusal. Bare `take item:T` consumes it on both exits. Ordinary and edited inputs stay live implicitly. `->` and `!` may list different places and types.

`meter.vive`

```vive
places: word

fn charge(edit balance, amount) -> before ! deficit
  if amount > balance fail amount -% balance
  old := balance
  balance = balance -% amount
  return old

pub fn settle(val balance, amount) -> left short
  if try invoke charge(edit balance, amount, before, deficit)
    return balance 0
  else
    return balance deficit
```

`settle(4,6)` handles refusal, returning `4,2`. The branch rules out underflow. Checked `-` would add a refusal path with `deficit` vacant. Use `edit balance` to edit the caller’s place.

### Spell the types and modes once

- `fn f(a b:word, edit row:Row, val step:u8)` groups names by type and mode. Types and commas end groups. Use commas between complex expressions.
- `true` and `false` are literals. Quote a conflicting role, as in `` fn read(`true`:word):word => `true` ``.
- One unnamed result follows the inputs, e.g. `fn read(src:bytes):bytes@src`. List places after `->` and `!`. Under `places: word`, `-> bytes` names a word result. `-> left.item` returns a taken group member.
- Without a default, a private `fn next(n:u8) => n +% 1` returns u8. `fn tail(a b:bytes) => b[1..]` returns `bytes@b`. Declare the result on public or indented bodies.
- In `-> hi lo:u8 count:word ! count tag code:u8`, count stays word on both exits. Both fresh pairs are u8.
- `places row:Row done:bool` sets file defaults. For headers use `signature: row:Row` or `signature edit: row:Row`. Explicit types and modes win.
- End the body with filled outputs or `return a, b + 1` in order. `fail code` supplies a refusal result. Bare `fail`, false guards and bounds failures must satisfy that exit.

### Bind, assign or alias

| Intention | Spelling |
| --- | --- |
| Infer a block local | `x := expr` |
| Declare or initialize | `let x:u32`, `x:u32 := 7` |
| Evaluate once and copy | `x y:u32 := u32(read()?)`, later `x = y = 0` |
| Write | `x = expr`, `row.count++`, `i--`, `dst[i] = v` |
| Join branches | Declare outside, assign with `=` on each reaching path. |
| Alias a field | `place total = row.count` |
| Copy now | `saved := row.count` |
| Transfer | `move item` as a consuming operand |
| Borrow | `r := &item` |
| Borrow a host row | `view row := group.rows[i]` |

`=` requires a known place, including a vacant output. Put labels on separate lines. Nested `:=` shadows outer names after the initializer. Declare primitive destinations before use. A vacant slot has no readable value.

**Assignment makes an output live.** For success-only `-> total`, accumulate into `acc := 0` across fallible steps, then `return acc`. For partial progress initialize `total` and declare `-> total ! total`.

Read only places live on every path. Restore loans and owners before looping. Fresh scalar x in `if try invoke f(src, x)` starts vacant each visit, even after a refusal writes it. For an existing x, `drop x` on live back edges. Join owners with a variant or exit separately.

## 3. Choose arithmetic before writing expressions

`word` is unsigned 64-bit. Use `u8` through `u64`, `i8` through `i64`, `bool f32 f64`. Conditions require `bool`. Test integers with `n != 0`. `type Delta = range<-60,60,i16>` fixes inclusive bounds. `domain Port = u16` requires explicit conversion. `domain Rank = 1..10` ends at 9, `1..=10` at 10. Convert intervals before bit operations.

### Range, width and order of evaluation

| Need | Expression or rule |
| --- | --- |
| Checked conversion | `T(x)`. Built-in numeric names always mean conversions in calls. Same-sign widening can be implicit. Convert explicitly between `word` and `u64`. `x = T(f()?)` assigns only on success. |
| A wide intermediate | Convert an operand **before** the operation. `word(x + 1)` still adds at the type of `x`. |
| Wrap at operand width | `+%`, `-%`, `*%`, `<<%`, `>>%`. Shift counts wrap modulo the data width. |
| A bit pattern | `u8.from_bits(x)` keeps the low byte. `i8.from_bits(255)` is −1. `u8(x)` refuses for 256. |
| Limits | `T.min`, `T.max`, e.g. `word.max`. |
| Extract bits | `x.bits[start,width]` takes a literal or type width, as in `x.bits[F.fraction_bits,F.exponent_bits]`. `x.msb`, `x.high`, `x.low` select the top bit or either half as words. |
| Bit counts | With `let n:word`, `clz n x` / `ctz n x` count leading / trailing zeroes in a word, 64 for zero. `std.bit_count` gives `bits_count_ones(x)?`. |

`std.bitmap` has `bitmap_exchange(edit words, bit, value, base)?`. It checks the index in `mutview<word>`, stores `value != 0` and returns the old bit. Base counts words, default 0.

`&&`, `||` and `if test then x else y` short-circuit. `min` and `max` evaluate left to right. Procedures and constructors shadow both. Selections keep the common type. Nested literals inherit operand widths. For `b:u8`, `max(b,255) +% 1` yields 0. Negative literals default to i64. `~0 == (-2 + 1)` holds.

`+ - *`, unary minus and shifts check by default. Zero divisors refuse. Signed division truncates toward zero, arithmetic right shift rounds down. Signed minimum divided by −1 overflows. Its remainder is zero. Group comparisons like `(a < b) == expected`. `& | ^` operate on bits, `!` negates a condition. For `b:u8` and `n:i16`, write `i16(b) < n`.

Set `arithmetic checked`, `wrapping` or `trap` for subsequent functions. Override after the name, e.g. `fn f [checked]`. Under `[trap]`, failed integer operations and conversions fault past `on fail`. Bounds still refuse.

`sizes.vive`

```vive
places: word

pub fn pages(n, per_page):word
  guard per_page != 0
  q := n / per_page
  if n % per_page == 0 return q
  return q + 1

pub fn fits(start count limit):bool => start <= limit && count <= limit - start

pub fn next_index(x:u8) => word(x) + 1
pub fn next_byte(x:u8):u8 => x +% 1

pub type Delta = range<-60,60,i16>
pub fn change(x y:i16):Delta => Delta(i32(x) - i32(y))
```

`pages` avoids `n + per_page - 1`. `fits` admits empty intervals at the end. `next_index(255)` gives 256, `next_byte(255)` gives 0. For `x:u8`, `x ^ ~0` flips eight bits. `step := 1 << x` shifts a word. In `(x + 1) + y`, a wider `y` cannot prevent byte overflow.

In `std.bit_indices`, `expand EachBit i mask` visits a snapshot’s set bits low to high. `DrainBits` clears before the body, `ScanBits` on advancing.

In `std.bit_unpack`, `bits_gather_lanes(x, k)?` packs the low k bits of each byte low first (k ≤ 8). `bits_spread_lanes` zeroes gaps. `expand StrideFields x 4 4 true u32 2` packs the low two nibbles per four into x, discarding the upper word half. `false` spreads. Choose power-of-two widths and strides, `0 ≤ kept ≤ stride`.

### Compute before narrowing

`scale.vive`

```vive
import std.word_product (product, wide_divmod)

pub fn scaled(a b divisor:word): word
  hi lo := product(a, b)?
  q r := wide_divmod(hi, lo, divisor)?
  return q
```

`wide_divmod` takes the high word first. Require a nonzero divisor and a one-word quotient. Three `word.max` inputs yield `word.max`.

### Floating point

`float.vive`

```vive
import std.float_int (ScaledIntegerToF32)
instantiate ScaledIntegerToF32 fixed

pub fn affine(a b c:f32): f32 => a * b + c

pub fn from_wire(bits:word): word
  x := f32.from_bits(bits)?
  y := affine(x, 2.0, 1.0)?
  return y.bits
```

`./vive run float.vive affine 1.5 2 1` returns 1082130432, the bits of 4.0. For exact inputs try `bits:0x3fc00000`.

`f32(n)` converts numerically. `f32.from_bits(raw)?` refuses nonzero upper bits. `f64.from_bits(raw)` accepts all 64. Match precision. `q:f32 := static(7 / 2)` gives 3.5, `f32(7 / 2)` gives 3. Multiply and add round separately. Use `fma(a, b, c)` for one rounding.

Signed zeros compare equal. With either operand NaN only `!=` is true. `min` and `max` keep the first operand's bits on ties and unordered pairs. In `fn cap<F:float>(x:F):F => min(x,0.1)`, the literal rounds at each precision.

By default, arithmetic including `sqrt(x)` rounds to nearest, ties to even. Division accepts zero. Any quiet arithmetic NaN is valid. Reference canonicalizes it. Copies preserve signed zero and NaN payloads.

`fixed(raw, scale)?` takes two’s-complement words and returns bits for raw × 2^scale. Round once, ties to even. Overflow yields signed infinity. Subnormal results become signed zero **after rounding**.

Within `with ambient`, covered floating operators use the host thread’s environment. Grant the containing file authority in `[native].trust`. Use `[checked ambient]` for an entire procedure, `[checked]` to select ordinary arithmetic. Calls use the callee’s lexical policy.

## 4. Compose calls, branches and loops

### Choose the call form by what happens on refusal

| Form | Use |
| --- | --- |
| `match try parse(src)` | Bind both exits in `ok(y) => …` and `err(code) => …`. Omit parentheses for an empty exit. |
| `y := parse(src)?` | Bind one result or propagate refusal. |
| `lo hi := split(x)?` | Bind in `->` order. `return split(x)?` forwards compatible results. |
| `put(edit dst, x)?` or `put edit dst x ?` | No success result. `edit dst` marks one place. `edit, dst` passes two. |
| `if try parse(src)` | Test success. Ignore fresh results that permit forgetting. |
| `if !try invoke parse(src, y) return 0` | Continue with `y` on success. |
| `while try invoke next(n, part)` | A new scalar output `part` starts vacant on each visit. |
| `invoke parse src y ?` | Supply places in declaration order. |
| `invoke parse src y else bad` | Jump to `bad:` on refusal. |
| `invoke parse src y -> good, bad` | Name both continuations. `either` joins compatible states. |

Logical calls supply live inputs. `invoke` takes parameters including `?slot`, then fresh `->` and `!` places. Use `..` for matching names and groups, `()` for none. In `if try invoke read(..g, value: n, code: why)`, g supplies inputs. Defaults fill skipped and trailing inputs.

`bounds.vive`

```vive
places: word

proc interval(?first, start, count) -> first past
  stop := start + count
  return start stop

pub fn span_length(start, count):word
  if !try invoke interval(lo, start, count, hi) return 0
  return hi - lo

pub fn endpoints(start, count) -> a b => interval(start, count)?

fn peek(src:bytes, i) => src[i]

pub fn following(src:bytes, n index):word
  if try invoke peek(src[..n], index + 1, octet) return octet
  return 256
```

`span_length` maps overflow and empty intervals to zero. `endpoints` distinguishes them.

In `following`, overflow or an invalid prefix propagates before entry. Only a failed read by `peek` yields 256. Check `n <= src.len` first to handle a short input locally.

### Evaluate once, publish deliberately

Calls read scalars and `val` inputs left to right, including in `invoke`. The caller releases saved copies on either exit. Edit first to pass the new value.

Swap with `a b = b a` or `r.x, r.y = r.y, r.x`. Tuples stage values. `set r(...)` writes in sequence. In `x y := f(a)?, g(b)?` edits by f survive g’s refusal. Validate in locals or publish progress on both exits.

### Branches and iteration

`control.vive`

```vive
places: word

pub fn mode(name:bytes):word
  return match name
    "r" | "read" => 1
    "w" | "write" => 2
    _ => fail

pub fn width(n:word):word
  if n <= u8.max return 1
  if n <= u16.max return 2
  if n <= u32.max return 4
  return 8

pub fn priority(urgent ready:word) -> rank:word
  if urgent != 0 then rank = 3
  else if ready != 0 then rank = 2
  else rank = 1

pub fn gcd(val a b):word
  while b != 0
    a b = b, a % b
  return a

pub fn odds(start, stop):word
  count := 0
  for i in start..stop
    if (i & 1) == 0 continue
    count += 1
  return count

fn clear(edit n)
  n = 0

fn tick(edit n, k)
  match k
    0 => clear(edit n)?
    1 => return clear(edit n)?
  n++

pub fn ticks(k:word):word
  n := 8
  tick(edit n, k)?
  return n
```

- Align `else` with `if`. Inline, use `if active then dst[i] |= mask`. A false test skips index and value. Omit `then` before transfers like `if test return a, b`.
- `if test then x else y` selects one value. Write `return` even on the last line. `return f(x)?` drops partial results on refusal.
- A statement match runs the first matching arm. `ticks(0)` gives 1, `ticks(1)` gives 0. Unmatched integers and bytes fall through. `|` groups literals. Quoted patterns test whole byte strings, including zeroes.
- `x := match tag`, `x = match tag` and `return match tag` require coverage. End integer or byte matches with `_`. `a b := match tag` selects a pair, `a b:word := match tag` a shared initializer. `if` selects one operand. `rows[i].rate = match tag` evaluates `i` first. Supply an inline value or indent statements ending in `yield value`. `yield fail` refuses the block. `return` leaves the function.
- `x in a..b` excludes `b`, `x in a..=b` includes it. List constants as `x in [2 5 9]`. Separate expressions with commas as in `x in [1 << 4, 31]`. `x in "ABC"` tests for byte values 65–67. These tests also work in static conditions. `guard a, b` checks predicates in order.
- `for i in ..n` starts at 0. `..=n` includes n, even `word.max`. `repeat n` omits the index. `repeat` with `until done` runs at least once. Backwards, decrement from n under `while i > 0` before indexing.
- After `while true` with all successes inside, end with `fail` to avoid implicit success with vacant results.

## 5. Represent data and lend it to a caller

### Products, field names and edits

Types can follow callers. `pub opaque record Item read id:word seal:word` exposes only id. Clients can match a `pub sealed variant`. Its module alone creates cases. JSON and Rust can read sealed results with public payloads and `derive copy forget`. Every field must grant the requested permissions. Dispose records lacking `forget`. Equality needs visible, comparable fields and ignores `repr C` padding. Records, resources and cases share field groups, `..Fields:T` and `places:` defaults. For `variant Delay = After ticks:u16=9 | Now derive zero(ticks: 1)`, `Delay.After()` stores 9, `Delay.After(..0)` stores 0 and `d:Delay := ..0` stores 1.

`region.vive`

```vive
pub record Point x y:word derive copy forget
pub record Region origin(*):Point w h:u16 derive copy forget

pub fn region(x y:word w h:u16): Region
  origin := Point(..)
  return Region(..)

pub fn translate(edit r:Region, dx dy:word)
  r.x, r.y = r.x + dx, r.y + dy

fn area(r:&Region): word => word(r.w) * word(r.h)

pub fn measure(dx dy:word): word
  r := region(1, 2, 4, 5)?
  translate(edit r, dx, dy)?
  return area(&r)? + r.origin.x
```

`origin(*):Point` exposes both fields, `origin(x):Point` only x. If y overflows, `translate` preserves x and y. Sequential `set` can change x first.

| Need | Spelling |
| --- | --- |
| Construct in field order | `p:Point := .(2 7)` or `ps := [Point(2 7), .(3 8)]` |
| Fill matching names | `Point(..)`, `Point(..src, y: 1)` |
| Fill remaining fields with checked zeroes | `Region(..0)`, `cells:Point[4] := ..0` |
| Copy selected fields | `x y := ..p` or `x := p.x` |
| Name fields as places | `place ..p`, `place p(x y)`, `place horizontal = p.x` |
| Open header fields | `fn distance(..p:&Point) -> word`, `fn reset(edit p(x):Point)` |
| Update in order | `set p(x, y: x + 1)` reads local x |
| Transfer fields | `pack pair left right`, `unpack pair left right`. Live sources, vacant destinations. |

In `fn reset(edit ..p:Point, x:word)`, `y = x` assigns the parameter to `p.y`. Parameters, results and explicit selections outrank wildcards.

`with edit item as ..` opens disjoint fields. Both exits retain edits. `place cell = rows[i]` saves i and tracks that position without a loan. Copies preserve snapshots.

### Borrow a field of an unknown type

`pair.vive`

```vive
record Pair<A,B> left:A right:B

fn right_of<A,B>(pair:&Pair<A,B>) -> out:&B@pair => &pair.right

pub fn second(x y:word): word
  using p := Pair(x, y)
  return right_of(&p)?
```

`&T` grants shared access. Lending a stored `destinations<T>` arena requires an editable owner because the reference can reserve and fill slots. `&B@pair` borrows from the caller’s pair, even for owning B. Temporaries cannot back results. Given `r:&T`, **`return &r` lends T again**. `second` reads the returned integer into a word. `dup value r` requires copyable T.

Keep parents live. End loans by scope or `drop` before moving, dropping, reallocating or editing the backing. Readers may overlap. Write disjoint fields or windows. `edit r:&T` edits the descriptor only.

### Sum types

`actions.vive`

```vive
variant Action = Keep | Set n:word | Scale n:word derive copy forget

fn apply(take action:Action, previous:word): word
  match action
    Keep => return previous
    Set(..) => return n
    Scale(n) => return previous * n

pub fn update(previous factor:word): word
  action := Action.Scale(factor)
  return apply(move action, previous)?
```

With `a:Action := Keep()`, the tag wins over a function or conversion named `Keep`. `Set(..)?` checks conversion of n. Test `a.tag == Action::Set`. Group fields as `Shift first last:word`. In a match `Set(..)` binds declared names. Cover every arm by value or reference. `case(item, Some, value)?` refuses a mismatch. Restore consumed owners before joining or exit separately.

Select `Option` and its helpers from `std.option`. `option_ref(&opt)?` lends the payload. `option_take(edit opt)?` extracts it, installing None. `option_put(edit opt, move item)?` accepts into None or returns the item. `with edit opt as Some(value)?` refuses a mismatch and restores the edited arm on either exit. Nest as `with edit row.data as Chunk(buf)?`.

## 6. Parse and write bytes

Borrow `bytes` or write through `edit dst:mutbytes`. `"\u{ff}"` is UTF-8 (C3 BF) and `b"\xff"` is one byte (FF). `.len` counts bytes without a terminator. Compare whole views with `==` or `!=`. `src[i]` reads a word. `src[i] in ":"` tests for 58. Stores above 255 refuse. Mask explicitly for truncation.

### Separate validation from commitment

`packet.vive`

```vive
import std.byte_copy (byte_copy, byte_copy_into)

fn field(src:bytes, edit pos:word) -> part:bytes@src
  n := src.u16be[@pos]
  start := pos + 2
  stop := start + n
  part = src[start,n]
  pos = stop

pub fn checksum(src:bytes): word
  pos := 0
  payload := field(src, edit pos)?
  guard pos == src.len
  acc := 0
  for b in payload
    acc += b
  return acc

fn encode(src:bytes, edit dst:mutbytes): word
  guard src.len <= u16.max
  needed := src.len + 2
  guard dst.len >= needed
  dst.u16be[0] = src.len
  byte_copy_into(src, edit dst[2,src.len])?
  return needed

pub fn example(): word
  buf:u8[8] := ..0
  used := encode("OK", edit buf[..])?
  return checksum(buf[..used])?
```

Reads and windows check bounds. `field` advances last, so refusal preserves `pos`. `checksum` rejects truncation or trailing bytes, yields 0 for `hex:0000` and 154 for encoded “OK”. `encode` checks width and extent before writing. Keep buffers disjoint.

### Return a window, preserve its origin

`halves.vive`

```vive
fn split(src:bytes cut:word) -> front back:bytes
  return src[..cut], src[cut..]

pub fn lengths(src:bytes cut:word) -> left right:word
  a b := split(src, cut)?
  return a.len, b.len
```

`./vive signature halves.vive --entry split` shows two `bytes@src` results. Implicit refusal drops earlier success-only loans in that return. Explicit handlers must clean up. For an earlier assignment, set `on fail drop(front)`.

A logical `fn` infers a unique lender even for fields of different types. Choose `@src` or admit `@left|right`. Name lenders around unanchored edits of potentially owning records. Scoped positions require anchors.

`fn prefix(row:&u8[4], n:word):bytes => row[..n]` lends shared storage. Inference prefers eligible input windows over references or slices. Specify `@row` or `@row|input` to override. Bind slice arguments to outlive the loan.

Compute scalars first, then `return kind, stop, src[start,size]`, or build the window in its result slot. Returning or moving a descriptor copy loses the loan.

### Know the unit of every index

| Expression | Meaning |
| --- | --- |
| `src[first,count]` | Start and length. Empty windows may start at the end. `edit` lends exclusively. |
| `src[first..stop]` | Omit either bound. `..=` includes the required last index. `..` excludes it. |
| `src.u32le[i]`, `src.u32le[@i]` | Read at byte `4*i` or byte `i`. |
| `dst.u16(order)[@at] += n` | Zero selects little endian, otherwise big endian. Field and result must fit. |
| `s:bytes<u24be>` | Same indexing. `s.stride` is 3, `s.len` counts whole cells, `s.bytes` includes tails. |
| `for i, v in src.u32le` | Cell index and word. Skips tails. |
| `src[4..].u32le`, `src.u32le[4..]` | Skip four bytes or four cells, respectively. |

Suffix `u16 u24 u32 u48 u64 f32 f64` with `le` or `be`. Aliases like `type LE32 = bytes<u32le>` keep these units. Read `i16.from_bits(src.u16le[i])`. Store `u16.from_bits(i16(x))` to check range. `i16(x).bits` sign-extends to word.

`layout.vive`

```vive
packed Header magic:u16be[0] version:u8[2] lanes:u32le

pub fn lane(src:bytes i:word): word
  guard src.Header.magic == 0xcafe
  guard src.Header.version == 1
  data := src[3..]
  guard data.len % 4 == 0
  return data.Header.lanes[i]
```

Brackets in a declaration fix byte offsets. Lanes begin at the view’s origin. Unaligned and overlapping layouts work.

Read bit fields with a cursor.

`bits.vive`

```vive
import std.cursor (bit_cursor_open_be, bit_cursor_read)

pub fn fields(data:bytes width:word) -> prefix value:word
  using cursor := bit_cursor_open_be(data, 0, data.len * 8)?
  tag := bit_cursor_read(data, edit cursor, 3)?
  n := bit_cursor_read(data, edit cursor, width)?
  return tag n
```

`hex:af 5` gives 5 then 15. `bit_cursor_open_le` reverses bit order. Use `byte_cursor_open` and `byte_cursor_read` for octets. Pass the original descriptor. Peeking never advances. Speculate with `cursor_fork(data, cursor)?`. Drop the trial or adopt its narrower interval with `cursor_commit(data, edit cursor, move trial)?`. Refusal returns the trial.

### Sequential progress

`read src[edit p] u8(tag) u16be(length)` and `write dst[edit p] u8(tag) u16be(length)` advance p per complete field. Refusal preserves progress. Stage fields and cursor for retryable reads. A private cursor cannot undo writes.

`text.vive`

```vive
import std.ascii (ascii_decimal, ascii_uint_exact, ascii_write_decimal)

pub fn ratio(src:bytes) -> numerator denominator:word
  stop a := ascii_uint_exact(src, 0, word.max)?
  guard src[stop] == 47
  b := ascii_decimal(src[stop + 1..], word.max)?
  guard b != 0
  return a b

pub fn decimal_roundtrip(n:word): word
  buf:u8[20] := ..0
  used := ascii_write_decimal(buf[..], 0, n)?
  return ascii_decimal(buf[..used], word.max)?
```

`ascii_uint_exact` takes a nonempty digit prefix within the limit. `ascii_uint` returns the next index, saturated value and overflow flag after all digits. `ascii_decimal` requires the entire view. Slash is 47. `"7/12"` succeeds, `"7/"`, `"7/0"`, `"7/2x"` refuse.

`ascii_write_decimal(dst, at, n)?` returns the end offset. `dst:mutbytes` retains the descriptor but permits stores, so omit `edit`. Allow 20 bytes per word plus one for newline.

In `std.byte_copy`, `byte_copy(src, edit dst)?` returns length. `byte_copy_range(src, edit dst, read, write, count)?` prechecks both windows, as does `byte_move(edit data, read, write, count)?` from `std.byte_ranges` for overlap. `byte_translate(src, table, edit dst)?` from `std.byte_translate` retains partial stores.

### Validate text without allocating

`unicode.vive`

```vive
import std.utf8 (utf8_validate)
import std.utf8_borrow (utf8_from_bytes, utf8_borrow_get, utf8_borrow_len)
places: word

pub fn status(src:bytes) -> ok prefix bad
  if try invoke utf8_validate(src, n, width)
    return 1 n 0
  return 0 n width

pub fn width_of(data:bytes, first stop):word
  using view := utf8_from_bytes(data)?
  using part := utf8_borrow_get(data, view, first, stop)?
  return utf8_borrow_len(data, part)?
```

`n` counts valid bytes. On refusal `width` counts the invalid sequence, zero for an incomplete suffix. Propagate with `invoke utf8_validate src valid error ?`. After validation count bytes outside `0x80..=0xbf` for Unicode scalars. A displayed character can span multiple scalars.

`BorrowedStr@data` operations need that same descriptor. `width_of` takes byte offsets on scalar boundaries. `hex:61c3a9 1 3` yields 2, `1 2` refuses. For owned text use `utf8_string_from_bytes` in `std.utf8`.

### Use a codec before hand-writing a byte loop

`codec.vive`

```vive
import std.serialization (frame_read)
import std.json (json_quote, json_quoted_len)
import std.byte_buffer (byte_buffer_zeroed)

fn quoted(src:bytes):buffer<u8>
  n := json_quoted_len(src)?
  using on fail buf := byte_buffer_zeroed(n)?
  end := json_quote(src, edit buf[..], 0)?
  return move buf

pub fn check_quote(src expected:bytes): word
  first count next := frame_read(src, 0)?
  guard next == src.len
  using token := quoted(src[first,count])?
  guard token[..] == expected
  return token.len
```

`hex:02610a hex:22615c753030306122` yields 9 for a quoted letter and escaped newline. `json_quoted_len` validates UTF-8 without allocation. `byte_buffer_zeroed(n)?` initializes n bytes. `byte_buffer_copy(src)?` owns a copy. Index the live prefix.

| Module | Operations |
| --- | --- |
| `leb128_read` | `next value = src.uleb64_prefix(at)?` defaults to canonical. Set `bounded=0` to truncate extra bits in a terminating tenth byte, `minimal=0` for redundant zero groups. `if try invoke uleb64_prefix src at bounded minimal next value issue` gets `UlebFault` on refusal. |
| `leb128` | `next value := uleb64_read(src, at)?` reads a canonical word. Require `next == src.len` to forbid trailing bytes. `end := uleb64_write(dst, at, n)?` can leave a prefix. Reserve one byte plus one per nonzero successive `n >> 7`. |
| `serialization` | `frame_read` checks a canonical unsigned LEB128 length and payload. `frame_write(src, edit dst, at)?` checks space for both before writing and returns the end. |
| `json` | `json_quote` checks encoding and space first. `next size := json_unquote(src, at, edit dst)?` decodes one token into the destination prefix. A failed decode can leave partial output. |
| `byte_scans` | `ascii_prefix_length(data)?` and `byte_common_prefix(a, b)?` count matching bytes. |
| `crc32` | For reflected IEEE CRC-32 seed `crc := 0xffffffff`, call `crc32_ieee_update(src, edit crc)?` per piece, return `crc ^ 0xffffffff`. |

## 7. Work on sequences without copying them

| Type in a logical signature | Storage and operations |
| --- | --- |
| `T[N]` | Fixed inline. `ids := [3 5 8]` gives `word[3]`. Type narrower elements explicitly. Separate expressions as `[x, -y]`. |
| `T[]` | Shared slice. Use `rows:Row[]` to return `&rows[i]`. |
| `view<T>`, `mutview<T>` | Shared or exclusive view of contiguous, representable native objects. `.len` is elements, `.stride` bytes per element. |
| `span` | Read-only words. Lend `xs[first..last]` from a span or word owner. |
| `owner` | Owned word allocation. `a[i]` reads a word. |
| `buffer<T>` | Owned growable storage with a live prefix. `len` and `capacity` differ. |
| `slots<T>` | Sparse storage with occupied and vacant positions. A valid index can still be empty. |
| `cell<T>` | Single owned heap cell. Index zero selects its item. |

Logical calls and `invoke` can pass one span or view to several readers. `f(data[..cut], edit data[cut..])?` lends disjoint read/write windows. Signed indices check nonnegativity **after** evaluation at declared width. An unrestricted scalar slice can supply a temporary, nonescaping shared native view. `u8[3][2]` holds two rows of three bytes.

`rows:bytes[] := [header payload[..n]]` borrows both regions. Pass `rows` or `rows[i][..n]` to a helper. The row check precedes the window check. `part := (if use then data[start..] else rows[i])[..n]` evaluates only the selected source.

### Choose what each visit does

`rows.vive`

```vive
pub record Point repr C x y:i16 derive copy forget

fn distance(rows:Point[]): word
  sum := 0
  for p in &rows
    x := i64(p.x)
    y := i64(p.y)
    sum += word(x * x + y * y)
  return sum

fn shift(edit rows:mutview<Point>, dx:i16)
  for place p in rows
    p.x += dx

pub fn shifted(dx:i16): word
  ps := [Point(0, -2), Point(4, 3)]
  shift(edit ps, dx)?
  return distance(ps)?
```

`shifted(1)` gives 39. Widen before squaring. For atomic `shift`, check additions before writing. Importers use `rows.Point` (§11).

- Pass arrays or vectors to `Row[]` or slice `items[first,count]` over live elements. Vector length is read before the next argument.
- `for x in xs` copies, `for i, x in xs` adds the index, `for x in &xs` borrows. Open `row(x y)` selectively. A window such as `xs[first,count]` or a selected `table.rows[key]` starts at index zero.
- `for i, place row in rows` accesses native fields without copying. `place ..row` opens all direct fields. Write `in edit rows[first,count]` for a writable window. `in &rows` fails for native views.
- `for set x in xs` updates a local, unchanged on empty input. `over a..b` or `over a..=b` sets the range once. Every reached access must fit.
- `where predicate` filters visits. Paired inputs like `for x y in table.rows[key] ys` require equal lengths before the first visit. With `over`, a short input can refuse after edits. Each index must fit the selected row.

`blend.vive`

```vive
fn blend(a b:view<u8>, edit dst:mutview<u8>)
  for x y place z in a b dst
    z = u8((word(x) + word(y)) / 2)

pub fn sample(): word
  a:u8[2] := [128 255]
  b:u8[2] := [0 255]
  dst:u8[2] := ..0
  blend(a, b, edit dst)?
  return word(dst[0]) + dst[1]
```

This yields 319. `where x != 0` reads y even when x is zero. Use `for x place y place z` to defer both y and z.

For ordered f32 column sums, write `import std.view_fold (ColumnSums)`. Use `expand ColumnSums 32 dst src cols rows first pitch` with signed byte strides as `word`. Handle zero rows first. Precheck both extents. Row zero seeds each sum.

### Traverse blocks and sorted data

`windows.vive`

```vive
import std.segments (Chunks, OffsetsFrom)
import std.slice_search (slice_binary_search)

pub fn first_mark(src:bytes, base count stride:word) -> index:word, found:word=0
  expand OffsetsFrom i at base count stride
    if src[at] != 0 return i, 1
  return count

pub fn nonempty_blocks(src:bytes width:word): word
  hits := 0
  expand Chunks src.len width first count
    for b in src[first,count]
      if b != 0
        hits += 1
        break
  return hits

pub fn locate(key:word) -> pos found:word
  values := [2 5 5 9]
  return slice_binary_search(values[..], &key)?
```

`first_mark` returns `i,1` on a nonzero byte, else `count,0`. Each reached visit checks `base + i * stride` and the read. `expand Offsets i at count stride` omits base. `expand Grid r c height width` rereads width per row. `break` exits the inner loop.

Scan contiguous windows directly. `Chunks` shortens the last chunk. Nonempty input requires positive width. `expand IndexedChunks n width i first count` adds an ordinal.

`slice_binary_search` borrows the sorted slice and the query. Check the flag. `locate(5)` gives `1,1` (first equal), `locate(6)` gives `3,0` (insertion point). Use `slice_equal(left[..], right[..])?` from `std.slice_compare`.

### Sort by a key

In `std.view_sort`, `view_median_index(rows first mid last)?` returns the median **position** by key, breaking ties in argument order.

`view_sort_unstable(edit rows[..])?` sorts in place. `view_heap_move_equal(edit rows[first,count])?` prechecks the range, chooses the right sibling on ties and promotes equal children. Both may reorder ties. `view_swap_at(edit rows, i, j)?` checks both positions before swapping.

Stable radix sort needs unsigned keys, copyable rows and disjoint scratch at least as long.

`events.vive`

```vive
import std.radix_sort (StableRadixSort)

record Event repr C kind time source:word derive copy forget
signature Batch edit rows scratch:mutview<Event>
fn at(e:Event): word => e.time
fn group(e:Event): word => e.kind
instantiate StableRadixSort rank Batch rows.len i rows[i] scratch[i] [at group]

fn order(edit rows scratch:mutview<Event>)
  guard scratch.len >= rows.len
  rank(..)?

pub fn stable(): word
  r := [Event(2 0 0), Event(1 5 1), Event(1 5 2)]
  s:Event[3] := ..0
  order(edit r[..], edit s[..])?
  return 100*r[0].source + 10*r[1].source + r[2].source
```

`rank` sorts by kind then time. The **last** key is primary. Sources 1 and 2 tie and retain order, yielding 120. Carry original indices to recover the permutation.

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

pub fn inspect(serial value:word): word
  using packet := make(serial, value)?
  data := &packet.body
  return data[0]
```

`owner.from body value ?` allocates one word or leaves body vacant. Guard refusal frees it. Success transfers it into packet, dropped after evaluating the caller’s result. Validate cheap independent conditions before allocating.

| Lifetime needed | Pattern |
| --- | --- |
| Local until block exit | `using v := make(...)?` or `using v:T := make(...)?`. Use `_` for an unnamed result. For an existing place use `using v = make(...)?` or `using v` once live. |
| Local in a shorter region | Indent a body under `using v`. The next sibling statement is outside it. |
| Transferred on success | `using on fail v := make(...)?`, then `return move v` or move it into a consumer |
| Result initialized early | `out = create(...)?` then `on fail drop(out)` before fallible work. On success leave out live. |
| Recover from subsequent refusal | `on fail return fallback`, `on fail drop(v)`, or `on fail` with an indented body |
| One exact lifetime boundary | `drop v` or `drop(a, b)` in order. Do not also schedule a drop. |

**Plain `using item` needs item live at disposal.** Reverse-order cleanup covers `fail`, loop exits and early returns. Return operands evaluate first. For transfer on success, `using on fail` installs `on fail drop(item)` after acquisition.

`?` and false `guard` propagate to the nearest handler. A handler that falls through propagates again. **Explicit `fail` skips refusal handlers**, including `using on fail`. Use `guard valid` to trigger them. `fault()` unwinds separately.

### Handle a refused transfer

`mailbox.vive`

```vive
import std.option (Option, option_put, option_take)

fn offer(edit slot:Option<owner>, take item:owner) ! item
  option_put(edit slot, move item)?

pub fn exchange(first second:word): word
  using slot:Option<owner> := None()
  let a b:owner
  owner.from a first ?
  using on fail a
    offer(edit slot, move a)?
  owner.from b second ?
  if try offer(edit slot, move b)
    return 0
  using b
  using held := option_take(edit slot)?
  return held[0] + b[0]
```

The first offer takes `a`. End its handler immediately after transfer. The second offer refuses and returns `b` unchanged. `option_take` empties slot. Even overflowing the sum releases both owners.

**Named `take` operands require `move`**, even words. `word(i)` retains i. Pass a constructor or `make(k, x)?` directly to drop disposable temporaries on later argument failure or refused transfer. To retry, name the item and use `if try`.

### Require an explicit finish

`requests.vive`

```vive
resource Pending request:word
opaque record Receipt request:word

fn begin(id:word) -> work:Pending => Pending(id)

fn confirm(take work:Pending, reply:word) -> receipt:Receipt ! work
  guard work.request == reply
  unpack work n
  return Receipt(n)

fn cancel(take work:Pending)
  unpack work n

pub fn completed(id reply:word): word
  work := begin(id)?
  if try invoke confirm(move work, reply, receipt)
    drop receipt
    return 1
  cancel(move work)?
  return 0
```

Only its defining module constructs or unpacks a `resource`. Containers holding one inherit its settlement duty. A mismatch preserves Pending for retry or cancellation. Issue a receipt after completion. If reporting fails, retain it and retry only reporting. Avoid faults with obligations that cannot unwind.

### Build a recursive value

`chain.vive`

```vive
import std.box (Box, box_new)
opaque variant Chain
  Empty
  Node key:word rest:Box<Chain>

pub fn newest(n:word): word
  using chain:Chain := Empty()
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

Box recursive values. `box_new` returns the chain on refusal. `box_ref(&box)?` borrows, `box_take(move box)?` extracts. Never overwrite the parent loan with `box_ref(link)?`. For shared traversal use predecessor indices in a vector. Disposal follows owned fields.

### Edit an installed value

`slots.vive`

```vive
record Bucket hits:word bytes:buffer<u8>

fn visit(edit bucket:Bucket, index:word):word
  bucket.hits++
  return word(bucket.bytes[index])

pub fn probe(cell index:word) -> seen value:word
  let table:slots<Bucket>
  slots.init table 2 ?
  using table
  let raw:buffer<u8>
  initial:u8 := 65
  count := 3
  buffer.repeat raw count initial ?
  row := Bucket(0, move raw)
  using on fail row
    slots.put table 0 row ?
  on fail return 0, 0
  match try visit(edit table[cell], index)
    ok(octet) => return table[0].hits, octet
    err => return table[0].hits, 0
```

`probe(0,1)` gives `1,65`. `probe(0,3)` gives `1,0` because hits changed before refusal. A vacant slot takes `on fail` and gives `0,0`. Failed selection keeps named offers with the caller.

| Primitive | Effect on success |
| --- | --- |
| `buffer.init dst cap ?`, `buffer.reserve dst cap ?` | Create empty, or grow to **total capacity** cap. Compare `vector_reserve` (§9). |
| `buffer.repeat dst count seed ?` | Initialize count copies of seed. |
| `buffer.put dst item ?`, `buffer.take dst item ?` | Move item to the end within capacity, or move the last item out. |
| `slots.init store cap ?` | Create vacant slots. `.len` counts occupied slots. Indices must be below `.capacity`. |
| `slots.put store i item ?`, `slots.take store i item ?` | Move into a vacancy or move out an occupied item. |
| `slots.borrow ref store i ?` | Lend an occupied item. Test presence with `if try slots.has(store, i)`. |
| `slots.find i store start limit` | Find the first occupied slot in `[start,limit)` or return limit. Works through a shared reference. |
| `cell.new box item ?`, `cell.take box item` | Move into a stable heap cell, or consume the cell and recover its item. |

Bind `n := src.len` before `buffer.init dst n ?`. A refused put keeps its offer. Editing a resident avoids having to reinstall it on refusal.

## 9. Use the standard collections

Use `import std.NAME` for the installed module. For a local file, write `import "my files/rows.vive" as r (Cell, read as get)`. Call `r.read` or `get`. Only listed names are short. `pub import` re-exports the list. Packages also select dependencies in `vive.toml`.

### Vector and set

`distinct.vive`

```vive
import std.owned_vector (Vector, vector_init, vector_pop, vector_push)
import std.owned_hash_set (HashSet, set_init, set_insert_if_absent)

fn distinct(input:word[]) -> values:Vector<word>
  using seen:HashSet<word> := set_init(0)?
  using on fail out:Vector<word> := vector_init(0)?
  for x in input
    inserted := set_insert_if_absent(edit seen, word(x))?
    if inserted != 0 then vector_push(edit out, move x)?
  return move out

pub fn last(): word
  input := [6 6 2 4 2]
  using xs := distinct(input)?
  guard xs.len == 3
  return vector_pop(edit xs)?
```

The set consumes duplicates. Popping yields 4. Empty pop refuses. `set_try_insert` refuses duplicates. `set_replace` yields `None` or `Some(old)`. Both return the offer on refusal.

| Generic vector operation | Contract |
| --- | --- |
| `xs:Vector<T> := vector_init(cap)?` | Empty live prefix with requested capacity. Supply a concrete T or a typed destination. |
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

For FIFO use `std.owned_deque`, `deque_init(n)?`, `deque_len(&q)?`, `deque_push_back(edit q, move item)?`, `deque_pop_front(edit q)?`. `deque_get(&q, i)?` lends in logical order. Advance with `deque_iter_next(view, edit cursor)?`. Store `opaque record Window q:Deque<u8> total:word` in `slots<Window>`. Subtract evictions, compute the new total, append, then commit.

### Maps

`names.vive`

```vive
import std.owned_hash_map (HashMap, map_copy_bytes, map_init, map_put_bytes)
import std.packed_bytes (PackedBytes)

pub fn remember(label:bytes n:word): word
  using dict:HashMap<PackedBytes,word> := map_init(0)?
  map_put_bytes(edit dict, label, word(n))?
  return map_copy_bytes(&dict, label)?
```

For byte keys, `map_put_bytes(edit m, label, move value)?` preserves embedded zeroes. Refusal returns the value. `map_remove_bytes(edit m, edit label)?` takes V.

With `m:&HashMap<PackedBytes,V>`, `invoke map_get_bytes m key resident ?` lends `&V`. For its buffer field, `return resident.data[..]` lends `u8[]@m`. A window of an input byte view uses `bytes@src`.

`map_len(&m)?` gives size. Pass `(edit m, move k, move v)` to the first three writes. Refusal returns both offers.

| Call | Behavior |
| --- | --- |
| `map_try_insert` | Refuse duplicates. Accepts linear values. |
| `map_insert_if_absent` | 1 if inserted. Drop duplicate offers and return 0. |
| `map_put` | Insert or replace the value, keeping the resident key. |
| `map_get(&m, &k)?` | Borrow `&V` from m. Missing key refuses. |
| `map_copy(&m, &k)?` | Copy V. Missing key refuses. |
| `map_remove(edit m, &k)?` | Take V. `map_remove_entry` also returns the stored key. |
| `map_copy_or_insert(edit m, move k, default_value)?` | Copy the resident or insert and return the default. |
| `map_intern(edit ids, move k)?` | Dense zero-based IDs if only interning from empty. |
| `map_intern_row(edit ids, move k, edit rows, move initial)?` | Dense append-only IDs. Keep existing or prefilled rows, else append initial. Consume both offers or return both. |

Use a local or `val k` for `&k`. End loans before editing.

`prices.vive`

```vive
import std.owned_hash_map (HashMap, map_copy, map_init, map_merge, map_merge_values)

opaque record LowerOnly

fn lower(old:&word, edit offer:word)
  let previous:word
  dup previous old
  guard offer <= previous

bind map_merge_values<LowerOnly,word> lower

fn quote(edit market:HashMap<word,word>, id price:word)
  map_merge<LowerOnly,word,word>(edit market, word(id), word(price))?

pub fn best(next:word): word
  using market:HashMap<word,word> := map_init(0)?
  id := 7
  quote(edit market, id, 100)?
  if !try quote(edit market, id, next)
    guard next > 100
  return map_copy(&market, &id)?
```

`map_merge<P,K,V>` inserts on a miss. Bind `map_merge_values<P,V>` for hits. **Omit K** because only values reach the handler. For counters add there with one lookup. Success replaces the resident. Refusal preserves it and returns the key and **current** proposal. `best(80)` gives 80, `best(120)` 100.

`map_edit` returns 0 on miss, 1 on completed hit. Edits survive refusal. `map_open` yields the extracted value and a ticket owning the map. `map_close` consumes both. Dropping the ticket destroys remaining entries.

### Bind a policy in the module that owns its type

`replace.vive`

```vive
import std.owned_hash_map (HashMap, map_copy, map_edit, map_edit_value, map_init, map_put)

opaque record Change target:word derive copy forget

fn replace(edit resident:word, edit previous:word, edit request:Change)
  previous = resident
  resident = request.target

bind map_edit_value<Change,word,word> replace

fn replace_existing(edit m:HashMap<word,word>, val key:word, target:word) -> hit old:word
  request := Change(target)
  previous := 0
  found := map_edit(edit m, edit key, edit previous, edit request)?
  return found previous

pub fn lookup(id:word) -> present previous current:word
  using m:HashMap<word,word> := map_init(0)?
  map_put(edit m, 9, 20)?
  h p := replace_existing(edit m, id, 11)?
  k := 9
  return h, p, map_copy(&m, &k)?
```

Bind `map_edit_value<Args,State,Value>` to a nominal Args **defined here**. An importer cannot bind to `word`. Edit **resident, state, arguments** in order. `lookup(9)` returns `1,20,11`, a miss `0,0,20`. Guard before editing to preserve the resident on refusal.

### Query an ordered index

`timeline.vive`

```vive
import std.btree (BTreeMap, btree_bound, btree_init, btree_try_insert)

fn latest<V>(events:&BTreeMap<word,V>, val t:word) -> item:&V@events
  pair := btree_bound(events, &t, 0, 1)?
  return &pair.value

pub fn find(t:word): word
  using events:BTreeMap<word,word> := btree_init(2)?
  btree_try_insert(edit events, word(9), word(32))?
  btree_try_insert(edit events, word(3), word(12))?
  found := latest(&events, t)?
  let value:word
  dup value found
  return value
```

The first five map operations also exist with the `btree_` prefix. `btree_bound(tree, query, exclusive, reverse)` lends the nearest pair. Nonzero flags exclude equality and search downward. Here 8 selects 3, 9 itself, 2 refuses. Save `k := pair.key`, end the loan, bind `entry := btree_remove_entry(edit tree, &k)?`, then `unpack entry key value`.

## 10. Share a contract without hiding effects

### Forward inputs by name

`routes.vive`

```vive
import std.strided_range (affine_slot_count)
places: word
signature Run origin count stride
signature Runs ..source:Run ..target:Run
record Stats reads writes:word=0 peak:word=2 derive copy forget

fn blocks(..Runs, width:word=8) -> reads writes
  return affine_slot_count(..source, width)?, affine_slot_count(..target, width)?

fn measure(edit history:slots<Stats>, i, ..Runs)
  edit history[i] as ..row ?
    reads writes = blocks(..)?
    peak .= max(reads writes)

pub fn compare(start count stride) -> a b high
  using history:slots<Stats> := ..0
  slots.reserve history 1 ?
  row := Stats()
  slots.put history 0 row ?
  measure(edit history, 0, start count stride, 0 count 1)?
  return history[0].reads history[0].writes history[0].peak
```

`Stats()` uses defaults, `Stats(reads: 4)` overrides one. `..0` zeroes even peak. Constructors forward like calls.

Groups flatten in order. `source.origin` selects one place, `..source` three. `reads writes = blocks(..)?` forwards inputs, defaults width to 8 and writes both results. `x .= f(y)?` evaluates x once as the first input and writes on success. In `edit store[i] as row(field) -> x:word?`, `yield field` binds x and continues. `yield fail` refuses the edit. A vacancy refuses before entry. Edits survive refusal. `return` and `fail` leave the enclosing function or closure. `return move job` transfers a captured owner only on the selected path.

`affine_slot_count(origin,count,stride,width)?` counts distinct aligned width-byte blocks visited. Stride carries signed bits. Empty runs give zero. Otherwise require positive width and representable addresses. `compare(7,9,2)` yields `3,2,3`. `byte_rows_envelope(width,count,stride)?` gives the first row's offset and enclosing size including gaps and final row.

| Context | Meaning of the range |
| --- | --- |
| `f(..)?` | Forward required paths such as `price.base` from a group or record. Optional inputs use defaults. Write `item: move item` for a transfer. |
| `f(a, .., z)?` | Fill the gap. Keep the comma before z. |
| `f(..row, n: limit)?`, `invoke f(..row, out)?` | Read fields by path (`row.group.x`) or use defaults. A shared loan allows other scalar reads. Labels override. Name frame destinations. |
| `f(..0)?`, `return ..0` | Initialize each missing place independently. |
| `signature Pair(edit a b:word)` | Splice `..Pair` into an input list. Types and permissions come from the signature’s definition. |
| `signature Read(x:word): word` | Reuse with `fn peek:Read => x`. |
| `lo hi := ..r` | Copy by field name. |
| `a b c := each [x y z] * 2` | Evaluate once per destination in order. |

Read or `val` integers allow defaults, including `u8.max`. For `fn f(a b:u8=1, x:word)`, `f(x: n)?` uses both defaults. `f(.., b: 9)?` uses 1 for a and forwards x. Keep labels in order. In `-> kind:word, width:word=8, flags:word=0` omit flags or both defaulted outputs. `each [x y] + each [p q]` pairs equal-length columns. Effects survive refusal.

Call the type owner’s `fn Run_size(r:Run):word` as `r.size()?`. Aliases share methods. `all [a b c].size()? >= n` and `any [a b c].flag` stop when decided. A reached method can refuse.

### Share a group and an opaque type

`pub signature` exports a nonempty input group with the provider’s types, modes and defaults. Re-export with `pub import`.

`data/vive.toml`

```toml
[package]
language = "1"
name = "data"
version = "1"
templates = ["lib.vive"]
```

`data/lib.vive`

```vive
pub import index (Index, ReadMask, index_mask)
```

`data/index.vive`

```vive
pub opaque mobile record Index<T> rows:slots<T> mask:word derive zero(mask: word.max)
pub signature ReadMask(index:&Index<word>, shift:word=0)
pub fn index_mask<T>(index:&Index<T>): word => index.mask
```

`cache/vive.toml`

```toml
[package]
language = "1"
name = "cache"
version = "1"

[dependencies]
data = { artifact = "../data.vpkg" }
```

`cache/lib.vive`

```vive
import data (Index, ReadMask, index_mask)
opaque mobile record Cache index:Index<word> hits:word
fn shifted(..ReadMask): word => index_mask(index)? >> shift
fn hit(edit row:Cache): word
  row.hits++
  return shifted(&row.index)?

pub fn visit(i:word) -> mask hits:word
  using rows:Cache[2] := ..0
  m := hit(edit rows[i])?
  return m, rows[0].hits
```

Run `./vive package pack data -o data.vpkg` then `./vive run cache --entry visit --inputs 1`. The result is `["18446744073709551615",0]`. Typed JSON uses decimal strings outside ±(2⁵³ − 1). Pass `&T` as a value of T, `T[]` as an array, `host` as an object and `str` as text. Inspect the archive with `./vive package signature data.vpkg --entry ReadMask`. To re-export a group, select it in a `pub import`.

`derive zero` accepts integers or constants in field order. Other fields use `..0`. Aliases inherit this empty value. A physical procedure can use `call ..0<Index<word>> out ?`. Shift defaults to 0. Only row 1 was hit, yielding `word.max,0`. Constructors keep ordinary defaults. `using bins:buffer<word>[4] := ..0` builds independent owners. Pass `edit bins[i]` to grow one. Edits survive refusal.

### Specialize an algorithm by type

In `fn first<T>(rows:T[]) -> item:&T@rows`, infer T from arguments and destinations independently of caller aliases, or write `first<u8>(rows)?`. For `type Cell<T> = T`, `Cell<u8>.max` is 255. A space before `<` selects comparison. Arguments set literal widths. `fn advance<T:integer>(x:T):T => x + 2` refuses outside `T.min..=T.max`. Widen before arithmetic. For fixed widths, `x.bits & T.bit_mask` keeps the low `T.bit_width` bits. Unrestricted integers support `~x` and `T.from_bits(bits)`. Other bounds include `T:key`, `T:ord` and `T:float`.

`weight.vive`

```vive
interface Weight<Item>
  fn cost(self:&Self, x:Item):word

record Rate factor:word derive copy forget
record Fixed price:word derive copy forget

fn bill(r:&Rate, x:word):word => r.factor * x
fn flat(f:&Fixed, x:word):word => f.price

impl Weight<word> for Rate
  cost = bill
impl Weight<word> for Fixed
  cost = flat

variant Plan
  Metered rate:Rate
  Flat price:Fixed
impl Weight<word> for Plan

fn twice<P>(policy:&P, val a b:word):word
  return Weight.cost(policy, a)? + Weight.cost(policy, b)?

pub fn total(mode n:word):word
  let plan:Plan
  if mode != 0
    plan = Metered(Rate(2))
  else
    plan = Flat(Fixed(3))
  using plan
  return twice(&plan, n, 1)?
```

Each receiver fixes one associated-type tuple. A bodyless `impl` delegates to the active case’s sole payload. To use `Price.cost` in another file, declare `pub interface Weight<Item>` and write `import weight (Weight as Price)`.

An open host table uses `dynamic`. Exporting `pub dynamic Port = Weight<word>` exposes its receiver methods even with a private `Weight`. Here `source` defaults to `&Self`. `labels` lends `bytes[]@source`.

`catalog.vive`

```vive
pub dynamic Catalog(source)
  fn labels(id:word) -> names:bytes[]
  fn count() -> n:word
```

For arithmetic on T, generate width-specific implementations.

`widths.vive`

```vive
methods Extent.length
record Range<T> lo hi:T derive copy forget
interface Extent<Width>
  fn length(self:&Self):Width

static for T in [u8 u16 u32 word]
  fn length_{T}(r:&Range<T>):T => r.hi - r.lo
  impl Extent<T> for Range<T>
    length = length_{T}

pub fn bytes_between(a b:u8):word
  r := Range(a, b)
  return r.length()?
```

`r.length()?` calls the selected `Extent.length(&r)?`. `bytes_between(8,3)` refuses. A generic binding can use `impl<T> Reader<T> for Box<T>`.

### Capture a local operation

`counter.vive`

```vive
pub fn count(start delta:word) -> value:word
  n := start
  add := fn(x:word) -> next:word
    n += x
    return n
  first := add(delta)?
  return add(first)?
```

The closure edits its captured `n`. Inputs 2 and 3 give 5 then 10. Moving a capture vacates it across calls. Keep its backing live.

## 11. Generate repeated code from one source

`./vive signature FILE` lists statement fragments, declaration families and public input groups. Tabulation precomputes values.

### Codes and lookup tables

Prefix `codes`, `table` and their `static` forms with `pub` to export rows and any lookup.
After `import palette as p`, read `p.Color::Blue`, `p.Color.width[i]` or `p.Color.len`. Iterate `p.Sizes` with `static for`.

`operations.vive`

```vive
codes Status = New Active=3 Done
codes Op lookup parse_op by text columns text:bytes weight:u16
  Read "r" 2
  Flush "flush" 8
  Write "w" 5

pub fn cost(src:bytes): word
  op := parse_op(src)?
  return Op.weight[op]

pub fn allowed(state:word): word
  match state as Status
    New => return Op::Read.mask
    Active => return maskof(Op Read Write Flush)
    Done => return 0
    _ => fail
```

Codes increment from zero or an assignment like `Done = 7`. Integer columns take `u8 u16 u32 word` or `u64`. `Op::Flush.weight` is 8. `Op.weight[i]` checks bounds. Keep `Op` free of local bindings when indexing. Bind `n := Op.len` before `if try`. Use `tag in Status::*` or `tag in Status::[New Done]`. `codes: Status` enables `::Done`, `codes: Status::*` bare names. Below 64, `maskof(Op Read Write: writable)` adds Write conditionally. Static masks require constant conditions. `nameof(Status, tag)` returns bytes or refuses gaps. In `static codes`, `(Scan Poll) (.. ..Op.text Op::Read.text) 4` joins name, column and cell.

`palette.vive`

```vive
static table Gains
  red 3, green 17, blue 9
record Color repr C ..Gains:u8 derive copy forget

fn tone(i:u8): Color
  tabulate 16
  static expand channel gain in Gains
    channel := u8(word(i) * gain)
  return Color(..)

pub fn rgb(i:word): word
  p := tone(u8(i))?
  return (word(p.red) << 16) | (word(p.green) << 8) | word(p.blue)
```

`..Gains:u8` fixes field order. Named tables store literal cells. Inline lists see enclosing bindings. In `static for field in Color`, write `p.{field}`, `Code::{field}` or `{field}: value` to substitute a name. Bare fields, members and labels stay literal.

`static for op n in [+% 1, *% 2]` with body `x op= n` adds one then doubles, wrapping both. Infix operators retain their normal precedence.

`tabulate N` precomputes `0..N`. All must succeed. Others run the body. `rgb(15)` gives `0x2dff87`. Input 16 refuses at green. Tabulate integers, Booleans or copyable products. Use `tabulate Op.len` for dense ordinals.

### Fragments and families

`lanes.vive`

```vive
fragment Clamp(place dst, input, ceiling:word)
  capped := min(input, ceiling)
  dst = capped

static table Widths
  small 4, large 8

static table Limits =
  static for size bits in Widths
    static mask := (1 << bits) - 1
    (size, mask)

pub family Caps(rows)
  static for size limit in rows
    fn cap_{size}(n:word) -> result:word
      expand Clamp(result, n, limit)

instantiate Caps(Limits)

pub fn both(n:word) -> low high:word => cap_small(n)?, cap_large(n)?
```

Input 40 yields 15 and 40. Fragments require `expand` and share the caller’s refusal path. Literals, defaults, constructors and built-ins resolve where written, even in `static for`. Generated declarations first see siblings from their own `instantiate`, including the interface in an `impl` or `dynamic` declaration. Arguments and inline list cells keep their scope. A composed name follows its first part. Types like `Mark<Arg>` and `u8[Lane.len + Arg.len]` can combine private names with client arguments. In `row.length()?`, the file supplying `length` selects the method.

- `x` or `x:T` saves one value. `place dst` binds one path. Both initialize in argument order. `static n` binds a constant. `syntax term` passes a name or repeated, possibly skipped expression. Group compound arguments. Defaults see earlier inputs. Pass every caller place. Body `..` sees fragment inputs and locals. Declarations, loop binders and labels are private. Share a label with `syntax done`. List other scratch places, e.g. `local high` for `mulhi high a b`.
- `..body` inserts an indented block including its exits. `expand Foo(..)` and `instantiate Bar(..)` forward required names and keep defaults. Pass `(base:word, delta:u8)` as one text argument. If a family ends with a procedure header, indent its body under `instantiate`.
- Inline forms `a:word[4] := [static for i in ..4 => base + i]` and `rows:bytes[] := [static for i in ..4 => data[i,1]]` evaluate once per selected row, in order until refusal. `v{i}` names an earlier binding.
- `static for i in 1..4` scopes 1, 2, 3 separately. `1..=4` includes 4. Try `..Color.len` or `..(2 * n)`. Use `lane{i}`, `{(4 * i)}` or `row.{field}`. In `static for bits in [4]`, `x.bits[..bits]` reads four low bits. Bind shifts outside braces. `static expand` keeps generated locals in one scope.
- Iterate rows, tables or codes. Use `static wide := n > 1`, `static if wide`, `static else`. After `static top := max(u8(1), 255)`, `top +% 1` gives 0 and `mask{top}` spells `mask255`. `instantiate Family(word)` uses the arithmetic policy at the family definition.
- Indent `pub fn read` under `namespace wire` to publish `wire_read`. Declare `places:` and `arithmetic` once per scope. Each static declaration branch or iteration has its own scope. A child may shadow a named place type. Dedenting restores the parent’s settings. An unnamed `namespace` keeps the prefix. A caller can write `import io (wire_read as read)`.

## 12. Write a native command and join work

### Give the program access to the host

Select dependencies and grant native providers separately. This POSIX command copies a file to stdout with one reusable buffer.

`show/vive.toml`

```toml
[package]
language = "1"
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
import std.os (Stream, os_arg, os_close, os_open, os_read, os_stdout, os_write_all)

fn pump(edit src dst:Stream)
  buf:u8[1024] := ..0
  while true
    invoke os_read(src, edit buf[..], n, err) ?
    if n == 0 return
    invoke os_write_all(dst, buf[..n], err) ?
    drop n

fn display(edit src:Stream)
  invoke os_stdout dst err ?
  if !try pump(edit src, edit dst)
    invoke os_close dst err either
    fail
  invoke os_close dst err ?

pub fn main()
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
| `format_decimal(n)?` in `std.format` | Returns owned bytes. Use `using digits := format_decimal(n)?` and write the populated view. |

### Run two checked workers

`workers.vive`

```vive
fn square(n:word):word => n * n

pub fn norm(a b:word):word !{spawn}
  match parallel square(a) | square(b)
    ok(x), ok(y) => return x + y
    ok(_), err => fail
    err, ok(_) => fail
    err, err => fail
    unstarted => return square(a)? + square(b)?
```

`norm(3,4)` returns 25. Both workers join before the selected arm runs. Only `unstarted` keeps both incoming frames untouched. A worker can refuse after an edit.

Declare `!{spawn}` after both exits of each public caller, even through a private helper or method. An unannotated private helper infers the requirement. `!{}` forbids it.

Split mutable bytes with `match parallel paint(edit dst[..cut]) | paint(edit dst[cut..])` or the same windows in `invoke parallel`. Invalid cuts run the caller’s refusal handler before launch. Readers can share incoming `span`, `bytes`, packed bytes and `view<T>`. Scalar reads and copyable `val` inputs get separate snapshots. Give edits and transfers disjoint storage. Opaque and sealed types need `mobile` for transfer, `derive share` for sharing and eligible fields. Check provider thread safety. Cancellation cannot undo writes.

In a `scope`, bind each child with `h := spawn square(n)?`. An optional `z := foreground square(m)?` ends the launch list. After joining, use `await h` once on each path before propagating refusal. A lone child without a foreground can return a mandatory resource. Peers need disposable results.

## 13. Choose a numeric domain or a variant

### Size the domain for the largest intermediate

A `type` alias names the same type. A `domain` gives a number its own identity. `domain Octet = u8` inherits an eight-bit representation, so complementing zero gives 255. A plain `u8` accepts Booleans directly. Convert for the domain with `Octet(x > 0)`. An interval alone supplies bounds. Use a represented type for bitwise and wrapping operations. In domains and loops, `..` excludes the end and `..=` includes it.

`squares.vive`

```vive
domain Count = 0..=10
domain Total = 0..=385

pub fn squares(raw:word):word
  count := Count(raw)?
  total:Total := 0
  for i in 1..=word(count)?
    x := Total(i)?
    total += x * x
  return word(total)?
```

`./vive run squares.vive squares 10` returns 385. Input 11 refuses at `Count(raw)?`. At 4, the square already exceeds `Count.max`. Convert the operand before multiplying. Converting the product afterward cannot rescue the intermediate. The largest product is 100 and the sum is at most 385.

A check can refuse inside an otherwise successful calculation. Use `[trap]` on a function when a failed numeric check must fault after cleanup. A handler for refusal cannot catch that fault.

### Choose between an exit and a stored result

Use `!` for roles returned on refusal. Use a variant when you want to store or pass a choice as one value. The call can still refuse independently.

`fractions.vive`

```vive
variant Reply = Ok value:word | Err code:word derive copy forget

fn step(a b:word):Reply
  if b == 0 return Reply.Err(0)
  q := a / b
  if q == 100 return Reply.Err(1)
  return Reply.Ok(q + 1)

pub fn display(a b:word):word
  reply := step(a, b)?
  match reply
    Ok(value) => return value
    Err(code) => return code
```

Zero divisors return `Reply.Err(0)` **on success**. `?` propagates a refusal such as overflow at `q + 1`. It leaves a stored `Err` for the caller to match. For reusable success and error types see `Result<T,E>` in `std.result`.

`choices.vive`

```vive
record Pair low high:word derive copy forget
variant Choice = Empty | Both pair:Pair derive copy forget

fn ordered(a b:word):Choice
  if a > b return Choice.Empty()
  return Choice.Both(Pair(a, b))

pub fn distance(a b:word):word
  choice := ordered(a, b)?
  match choice
    Empty => return 0
    Both(pair) => return pair.high - pair.low
```

Construct a payload in field order. Use the qualified tag `Choice.Both` when inferring a new value’s type. Each arm binds only its own payload. Write `return` to leave the function, even in a one-line arm.

### Import a nominal type with its operations

`ledger/units.vive`

```vive
pub domain Volume = 0..=1000

pub fn twice(v:Volume):Volume => v * 2
```

`ledger/use.vive`

```vive
import units as u

pub fn adjusted(raw:word):word
  v := u.Volume(raw)
  if raw > 500 return 1000
  return word(u.twice(v)?)
```

`./vive run ledger/use.vive adjusted 7` returns 14. Reuse `u.Volume`. Redeclaring the same interval creates a different type.

## 14. Handle refusal and keep track of the backing storage

### Report a short read

`wire.vive`

```vive
pub fn pair(data:bytes, start:word) -> value:word ! code:word
  on fail fail 1
  return data.u16be[@start]

pub fn read_or_zero(data:bytes, start:word):word
  match try pair(data, start)
    ok(value) => return value
    err(code) => return 0

pub fn flip(edit data:mutbytes):word
  for place byte in data
    byte ^= 255
  return data.len
```

`[start]` counts complete two-byte elements. `[@start]` counts bytes. A checked read also handles the largest word offset. If you must preflight a span, test `start <= data.len && width <= data.len - start` before forming the end.

`./vive run wire.vive pair hex:1234 0` returns 4660. With `hex:12`, `pair` refuses with code 1. `match try` selects the call’s exit. `read_or_zero` deliberately makes a short read indistinguishable from a valid zero. The `flip` loop edits each byte in place. Inspect `mutableBytes` even after refusal.

### Choose which error survives a failed close

`permit.vive`

```vive
resource Permit number:word

fn acquire(n:word) -> permit:Permit ! code:word
  if n == 0 fail 1
  return Permit(n)

fn close(take permit:Permit) ! code:word
  unpack permit n
  if n == 2 fail 2

pub fn report(n:word, abort replace:bool):word
  match try acquire(n)
    err(code) => return code
    ok(permit) =>
      primary:word := if abort then 3 else 0
      match try close(move permit)
        ok => return primary
        err(code) => return if replace || primary == 0 then code else primary
```

Only successful acquisition creates a permit. Both exits of `close` consume it. Save the earlier error before closing, then choose which error to report. Never retry a consumed handle.

| Inputs `n, abort` | `replace = false` | `replace = true` |
| --- | --- | --- |
| 0, true | 1, acquisition failed | 1 |
| 1, false | 0, completed | 0 |
| 2, false | 2, close failed | 2 |
| 2, true | 3, original error | 2, close error |

Use scoped cleanup (§8) for ordinary disposal. Use an explicit consuming call when the caller needs the close error.

### Give validated data a type

`validated.vive`

```vive
pub opaque record Body anchored bytes data:bytes

pub fn verify(src:bytes) -> body:Body@src
  guard src.len >= 2, src[0] == 1, src[1] == src.len - 2
  payload := src[2..]
  pack body payload

pub fn extract(src:bytes, take body:Body@src) -> part:bytes@src
  unpack body part

pub fn length(src:bytes):word
  checked := verify(src)?
  part := extract(src, move checked)?
  return part.len
```

Only this module can construct or unpack `Body`. `@src` ties its descriptor to the same input storage. Another view containing equal bytes cannot stand in for that input. End the loan before editing or freeing the backing storage.

`&T@a|b` lists possible lenders. Keep both live. For two required roots, use `opaque record Side anchored bytes length:word` and `opaque record Pair paired left right left right:Side`. With `x:Side@a` and `y:Side@b`, `pack pos x y` produces `pos:Pair@a&b`. Pass both roots in order. `anchored Store via file` selects storage within one store.

**Primitives take slots or literals.** Stage computed arguments first.

For `proc split(val x:word, a? b?:word) ok(=, a, b) err(=, a)`, indent the body. Write `return ok(a = x, b = x >> 4)` or `return err(a = 7)`. Both retain `x`. Refusal leaves `b` vacant.

## 15. Read or write a physical Core procedure

Use `proc` within the file and `pub proc` for importers. Repeat a method’s `read` on each implementation.

`charge.vive`

```vive
proc multiply(n rate cost?:word) ok = cost err =
  locals hi:word
  mulhi hi n rate
  eq hi 0 ?
  mul cost n rate
  return ok
end

pub proc budget(units rate credit left?:word) ok = left err =
  locals cost:word
  call multiply units rate cost ?
  le cost credit ?
  sub left credit cost
  return ok
end

pub fn available(units rate credit:word):word => budget(units, rate, credit)?
```

Physical `mul`, `sub`, `add` wrap. Reject a nonzero high product and insufficient credit. `budget` returns 7 for `4 3 19`, refuses `4 3 9`.

| Piece | Meaning |
| --- | --- |
| `proc f(...) ok ... err ...` | Finish with `end` on its own line. |
| `x:word`, `val x:word`, `dst?:word` | Live, detached value, vacant. `?` **follows** the name. |
| `ok = dst err =` | Retain all live inputs. Publish dst on success. |
| `ok result err source` | Enumerate live boundary places. Others must be vacant. `-` means none. |
| `locals i j:word item:owner` | Two words and an owner, initially vacant. Disposable scalars may remain live at return. |
| `set n 0`, `add n n 1` | Destination first. Use slots or literals. |
| `lt a b ?`, `eq a b else done` | Continue if true. Else refuse or branch. |
| `select.lt out a b x y` | Copy x if a < b, else y. Both live. Also `select.eq`, `select.le`. |
| `select.nz step reverse back front` | Choose back if reverse is nonzero, else front. Both live. |
| `jump again`, `again:` | Jump and label. In `fn` use `goto again`. |
| `call f a b out -> hit miss` | Full frame. Branch with the selected live set. |
| `move source dest` | **Source first**. Vacate source and fill vacant dest. |
| `return ok`, `return err` | Publish an exit. `fault` unwinds separately. |

For `type Rows = owner[4]`, `locals p:array<Rows,prefix>` owns a prefix. `array.begin p` starts empty, `array.open p rows` takes a full array. `prefix.put p item` appends, `prefix.take p item` pops, `prefix.exchange p i item` swaps, `array.close rows p` takes a full prefix. Handle refusal with `else label` and operands retained. `drop p` disposes its elements.

Generated headers group slots by type and mode. `?` marks one vacancy. `read` forbids writes. `val` edits a copy. `edit state:State` updates a retained object. `edit:word` names a slot. A typed list can include `@tx` or `%Message.empty`. Use `in` for untyped slots. `in x y:word` leaves x vacant. `=` preserves **liveness**. Values can change. Delay success-only writes.

- `bytes.len n src` counts octets. `bytes.load x src i ?` and `bytes.store dst i x ?` access one. `bytes.read x src i u32be ?` and `bytes.write dst i u32be x ?` use byte offsets. Stores check extent and value first.
- `owner.new data n ?` allocates n words. `owner.store data i x ?` writes a word. Read with `owner.load x data i ?` or `ref.load x loan i ?` on a shared reference. `drop data` disposes of a live owner.

`transfer.vive`

```vive
proc inspect_first in data:owner value?:word ok value err data
  owner.load value data 0 ?
  drop data
  return ok
end

pub proc inspect_one in seed:word result?:word ok = result err =
  locals data:owner
  owner.from data seed ?
  call inspect_first data result else reclaim
  return ok
reclaim:
  drop data
  return err
end
```

Only inspection failure reaches `reclaim`. Settle different live sets before joining. Primitives also work in logical bodies.

`./vive ssa FILE NAME` shows lowered instructions. Full machine observations can include release receipts hidden by a scalar wrapper.

## 16. Package and export a stable boundary

Export concrete public wrappers for promised specializations.

### Link a C caller

`levels/vive.toml`

```toml
[package]
language = "1"
name = "levels"
version = "1"

[exports]
sample = "vive_sample"
peak = "vive_peak"
suffix = "vive_suffix"

[dependencies]
std = { modules = ["slot_state"] }
```

`levels/lib.vive`

```vive
import std.slot_state (EnsureState)

pub fn sample(src:bytes<u16le>, at:word):word => src[@at]
pub fn suffix(src:bytes, at:word) -> part:bytes@src => src[at..]

pub fn peak(edit history:slots<word>, x:word):word
  expand EnsureState(history, 0)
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

C writes results only on success. Entry rejection leaves inputs untouched. Completed edits survive refusal. For named copyable results on both exits, add the symbol to `[native]` `value_roots`. Read `->` on `ok`, `!` on `refused`.

Zero one `vv_slot_state` per history. `expand EnsureState(s, create()?)` fills vacant slot zero. Then use `update(edit s[0], x)?`. `s:&slots<T>` takes `const vv_slot_state *`. Faults invalidate edited handles. Disposal releases residents and resets the handle.

Import each operation from `std.slot_state`. Decide who keeps a refused item.

| What the caller needs | Operation |
|---|---|
| Reserve | `state_reserve_index(edit s, i)?` checks i and grows, preserving residents. |
| Fill a vacant reserved slot | `state_put(edit s, i, move item)?` returns item on refusal. `state_insert(edit s, i, move item)?` drops it. |
| Grow or replace | `state_store(edit s, i, move item)?` drops the old item on success, returns the offer on refusal. |
| Edit resident and store | `expand WithSlot(s, i, item)` restores edits on fall-through and propagated refusal. Keep i vacant. Settle item on explicit exits. |

`state_store(edit s, i, create()?)?` disposes of a rejected temporary. Indent a named transfer under `using on fail item`, ending the handler before a later call can refuse.

Match headers to `vive/runtime`. Keep writes disjoint. Never copy an owner. End loans before editing, moving or releasing owners. Dispose before unloading.

- `bytes` takes pointer and byte count. `bytes@src` returns via `vv_bytes *` (`data`, `len`). For `record Row repr C id:word derive copy forget`, `view<Row>` takes `const vv_obj_Row *` and element count. Use `field_id` or `f0`. Typed slices return `vv_slice`.
- Export an owned `pub record Image` or `pub opaque mobile record Image`. Start with `vv_owned_Image x = {0};`. Pass `&x` to create or edit, `vv_borrow_Image(&x)` to read. Release a live value with `x.drop(&x.value); x.drop = NULL;`. A vacant carrier has no drop function.
- Define `VIVE_CPP_NAMES` before the header in C++17+ for `vive::types::Row` or `vive::codes::Color` from `codes Color c`.
- C++20 with `VIVE_CPP_SPANS` adds `vive::borrowed::vive_sample(bytes, 1, &out)`. `vive::slot_state` owns a store, `vv_val_Image` an inline record. Both move and reset.

Alias the package class with `using`. Avoid reserved names and macros. Pass `{bytes}` directly, **bare `bytes` to `get_if`** for deduction. One public reference gives a nullable pointer. Scalars, tuples, private references and ranges give optionals. A present range has `data()` and `size()`, possibly zero. Supply owner destinations. Put `vive::borrowed::values` first for native floats. Link `levels/read.cpp` as above with `c++ -std=c++20`.

`levels/read.cpp`

```cpp
#define VIVE_CPP_NAMES
#define VIVE_CPP_SPANS
#include "levels.h"

using f = vive::functions::levels;
int main() {
    const uint8_t bytes[] = {17, 1, 2};
    using vive::borrowed::get_if;
    auto end = get_if<f::suffix>(bytes, 3);
    uint64_t out;
    return !f::sample({bytes}, 1, &out) || out != 513
        || get_if<f::sample>(bytes, 2).has_value()
        || !end || end->size() != 0 || get_if<f::suffix>(bytes, 4);
}
```

### Package decisions

- Set `sources = ["a.vive", "b.vive"]` to replace `lib.vive`.
- Add `codec = { path = "../codec", version = "1" }` under `[dependencies]`. Use `import codec (read)` or `import codec.packet as wire`. `./vive deps DIR` lists selections, `lock DIR` records them and `check DIR --locked` verifies them.
- Under `[exports]` map entries to distinct ASCII C identifiers starting with `vive_`. For grouped `[[exports]]` set `prefix = "vive_codec_"` and `procedures = ["read", "write"]`.
- A named `[[module]]` lists `sources` and may share declarations through an `interface` file. Quote dotted export names.
- `./vive build DIR --kind shared -o FILE --header HEADER` builds a shared library. `./vive package emit DIR -o OUTDIR` stages C. Build with the listed units and runtime.
- Build a dependency with `./vive package pack DIR -o codec.vpkg`. Select `codec = { artifact = "../codec.vpkg" }` and keep the same imports.
- For an executable, `./vive build FILE --entry f --inputs 7 -o PROGRAM` fixes inputs. On Linux `./vive build-lib FILE --entry f --export-name vive_f -o NEWDIR` accepts runtime arguments. After `struct vive_f_result r = vive_f(7);`, read `r.out_v0` if `r.ok`.
- `./vive emit-core-export FILE --entry f --export-name e -o low.vive` names the Core entry `e`. Instructions between `= core` and `end` keep paths like `price.base`. Use `= core(out)` for an anonymous result. Print C with `./vive export low.vive e vive_f`. To grant copied C bindings, add `--trust-foreign-module low.vive`.
- `./vive bind-rust sizes.vive ffi pages vive_pages` emits C and Rust. Link `ffi/vive_pages.c` compiled with `-Icore/runtime`. Use `include!("ffi/vive_pages.rs");`. `evaluate(123,10)` gives `Some(13)`, zero divisor `None`. `values` names public copyable records and variants. Match `values::Reply::Ok(n)`. Edits take `&mut T`. A returned loan keeps its named inputs borrowed.

### Let Surface choose how to handle a Core refusal

`ratio/vive.toml`

```toml
[package]
language = "1"
name = "rates"
version = "1"

[[module]]
name = "rate"
interface = "interface.vive"
sources = ["divide.vive", "policy.vive"]

[exports]
"rate.bounded" = "vive_rate"
```

`ratio/interface.vive`

```vive
fn divide(n d:word) -> q:word
pub fn bounded(n d cap:word):word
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
implements bounded(value, divisor, cap)
  match try divide(value, divisor)
    ok(q) => return min(q, cap)
    err => return cap
```

`./vive run ratio --entry rate.bounded --inputs 17 4 9` returns 4, or 9 for divisor zero. Only `rate` sees `divide`. Other packages import `rates.rate` and can name `n`, `d` and `cap`. Implementations inherit types, permissions, defaults, exits and origins.

### Call existing C code

`foreign/vive.toml`

```toml
[package]
language = "1"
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
extern c fn read_code(channel:word) -> code:word = device_code value
extern c fn reader_address() -> addr:word = device_reader value
extern c noescape fn indirect(fp x:word) -> code:word = *fp(_) value
extern c noescape fn decode(src:bytes, n:word) -> code:word = unpack_code(data:const void*, _, out:uint64_t*) zero

fn channel(src:bytes):word => decode(src, src.len)?

pub fn test_codes()
  guard read_code(16)? == 0
  guard read_code(19)? == 3
  fp := reader_address()?
  guard indirect(fp, 34)? == 2
  if try indirect(0, 34) fail
  guard channel("\0")? == 0
  if try channel("ab") fail
```

Run `./vive test foreign`. Grant the defining package, version and path. Link with `--provider-object FILE`. `value` accepts zero as data, `zero` requires status zero, `nonnegative` checks signed status and `nonnull` checks an address. The default uses a Boolean outcome and staged outputs.

Give one C hint per operand. For a view, `_` passes pointer and length. `data:const void*` passes only the pointer, so pass `src.len` as `n`. `out:uint64_t*` supplies `code`. Construct `opaque record Pin dispose c unpin id:word` after acquisition. Grant its file for `void unpin(uint64_t)`.

Indirect calls take a trusted address first. Parenthesize hints after `*fp` for the remaining inputs. Null refuses. Match the pointer type, here `uint64_t (*)(uint64_t)`.

Promise `noescape` only when borrowed addresses stay within the call, `threadsafe` only for concurrent providers. Verify on the native target.

## 17. Repair the first failing boundary

Check failing and passing calls.

| Symptom | First thing to try |
| --- | --- |
| Unexpected `fn`, colon or brace | Indent the body (§1). For one unnamed result use `(inputs):word`. |
| Unknown type or literal | Declare domains, convert nominal types, annotate bindings. Try `places: word`. |
| Unknown call or arity | Check imports, visibility, types and destinations **from the caller**. |
| `S_CALL`, `S_EFFECT` | Use `val` to copy, `edit` to write, `move` to consume, `&` to share. |
| “must be vacant” | Drop occupied destinations (§2). Delay writes or publish on both exits. |
| “not definitely live” | Trace argument failures, moves, shadowing `:=`, empty loops and skipped initializers. |
| Missing origin | Use `@input` and keep it live or return an owned copy. |
| Outstanding borrow | End loans before resizing or disposal. Open sibling fields or disjoint windows. |
| Wrong output | Check exit, tuple order, narrowing, endianness, units and state after refusal. |
| Unsupported export | Specialize. Check host types and exits. Scalar `edit` takes a pointer in C. |

### Ask the compiler a small question

Extract the examples from the checkout root.

<!-- vive:run -->
```sh
D=$(mktemp -d)/examples
python3 scripts/check_agent_guide.py --extract "$D"
./vive signature "$D/distinct.vive" --entry 'vector_push<word>'
./vive signature "$D/data/lib.vive" --entry ReadMask
./vive signature std.search --entry lower
./vive inspect "$D/meter.vive" settle line:10 --shorten --try 'if try invoke charge(..)'
./vive package calls "$D/demo" --entry test_score
./vive package signature "$D/ratio" --entry rate.bounded
```

`signatures` lists input paths, defaults and exits even for unfinished bodies. `templates` lists expansions. `inspect` tests changes and shows each slot's declared `sourceName`. Here `sameBody` is true. Dropping `invoke` in `tick` (§4) changes behavior. `core/.lake/build/bin/declarations --within FILE` includes private names and physical masks.

For `??prior`, try `./dev holes meter.vive --fill prior old` (installed `vive holes`). Fills check together in memory. Packages take `--project DIR`.

`./vive opt probe packet.vive checksum -- hex:00024f4b` compares native C to Reference. Check `match: true` **and** answer 154. Select `CC`. Wrap loans or refusal-only results in a scalar caller (§6).

`./vive run mailbox.vive exchange 2 3 --deny-allocation 1` refuses the second nonempty allocation or growth. Check cleanup. `--max-elements N` budgets Reference allocations, `--fuel N` instructions. Fuel exhaustion is an interpreter error.

### Verify behavior

1. Test every export through imports.
2. Cover empty inputs, bounds, offsets, duplicate keys and unequal bytes.
3. Force refusals during acquisition, edits and cleanup. Inspect state before retrying.
4. Test headers and providers with `./vive test DIR --sanitize address,undefined`.
5. Count allocations, copies and passes. Inspect `./vive loops FILE ROOT` and measure real inputs. In `./dev coverage FILE NAME` read `status`, `claims`, `assumptions` and `firstUnsupported`. Trace `workerSafety` failures to faults or foreign calls. Framing proofs do not establish algorithmic correctness.

### Maintain this file

<!-- vive:run -->
```sh
python3 scripts/check_agent_guide.py
```

Use `--native` for C probes, `--installed` for the wheel. After integration run `make docs-budget` and retest changed and displaced skills with `scripts/probe_agent_guide.py` and unseen tasks.
