# Update a draft program for Vive 1

Start with a copy and keep the original
compiler, dependencies, inputs and expected outcomes available. The
[edition record](spec/CHANGES.md) lists the changes since each draft.
The [1.x compatibility policy](spec/CPU.md#compatibility-policy) begins
with language 1.

## Preview a checked upgrade

For draft 522 to draft 523, use a trusted draft-522 wheel in a separate
environment. `--previous-sdk` selects executable compiler code. Verify
the wheel against its release checksum before installing it.

```sh
old=$(old/bin/python -I -c 'import pathlib,vive; print(pathlib.Path(vive.__file__).parent)')
vive migrate project --from draft.522 --to draft.523 --previous-sdk "$old" --preview > review.json
vive migrate project --from draft.522 --to draft.523 --previous-sdk "$old" --proposal review.json --apply
```

Review the preview before running the second command. It quotes a mode
name only where the new reader diagnoses ambiguity. For changes requiring
a decision, pass `--edits changes.json` to preview a list of replacements.
Each needs a package-relative `file`, zero-based Unicode scalar `start`
and exclusive `stop`, exact `before` text and replacement `text`.

The two compilers check the same selected dependencies and library
sources. The preview compares checked public contracts, providers,
worker bodies, effects, bindings, slots and both exits. Swapping the
private workers bound to `price<u8>` and `price<u16>` changes `price`
even if both worker bodies stay the same. If `width<T>()` returns
`sizeof<T>()`, changing the only field of a private `Cell` from `u16`
to `u32` also changes a caller of `width<Cell>()`. Inspect
`changed_workers` even when `changed_steps` is empty.
A reexport can also depend on a private disposer. If `forward<T>`
calls `reserve<Grain,T>` and that worker owns `slots<Grain>`, review
changes to the disposer of `Grain` even while `T` is open.
The same applies if `choose<P,Grain,word>` can select `reserve`
when the caller supplies `P`. An exact binding that bypasses `reserve`
does not add that storage dependency. The same exclusion holds through
a helper: if `relay<Choice>` bypasses the call, a receiver that only
matches `Choice` cannot select storage inside it. An `integer` bound
also excludes a record receiver. Check the caller's storage too. If a
selected binding fixes `P` to `Grain`, the caller's own `slots<P>` can
require `close` even when the selected worker has no storage.
If `forward` also calls a public `permit<Q>` with no binding yet,
a client can supply `permit` for its own record. The preview still
reports the change to `close`. A client can also override a public
`policy fn` for that record, even before the first supplier binding.
That permission also applies to a public method or policy taking a
slice, but not to an ordinary generic function. A client cannot
override a policy for `word` or for a record owned by the supplier.

Check the requirements of the selected body. For example, a call to
`ref.hash` on `&P` requires `P` to be a key even if the signature
does not say `P:key`. A resource without key support cannot select
storage through that body. If only a policy default uses `ref.hash`,
an override that replaces it need not perform the hash.
If the caller also hashes the value, replacing the policy cannot
remove the caller's own requirement.

A live `Ticket` without a disposer cannot be held across a faulting
call. Replacing the policy with a nonfaulting implementation can make
that path valid. The preview therefore checks storage on that path
even if the supplier's original policy faults. A value explicitly
dropped by the caller still needs a disposer.
An implicit cleanup hook counts as a dependency, but its exit status
is discarded. Calling the same worker explicitly can propagate a fault.
Two calls to the same policy with the same type arguments use the same
implementation, even when a helper makes the second call.

Check literal ranges as well as the `integer` bound. For example,
`x == 128` excludes `i8`. A value in `range<1,99,u8>` can be compared
to `128` but cannot store it. When selection fixes the type arguments,
the preview also checks whether a byte window would expose padding
and whether a worker meets the required call permissions.
If `send<Grain>` selects a pure worker with no slots for `Grain`, its
disposer need not block isolation. Storing `Grain` inside a helper
does block it. Check the worker actually selected by the client.
The same distinction applies to `send<Grain,T>` while `T` is open.
If only `send<Grain,word>` bypasses storage, do not rely on an
isolation promise from a wrapper that accepts any `T`. Check the
specific application, including through a reexport. A plain receiver
can still select storage for a native argument introduced inside a
helper. The absence of a published effect bound does not mean the
effect list is empty.
A change to these permissions alone can place a helper in
`changed_workers`. Check for the disposer itself before attributing
the change to cleanup.
An unrelated binding no longer allows a byte view of a padded record.
Use a layout without padding or convert its fields separately.

If the same receiver uses `Store<Item>` twice, the associated `Item`
must agree across both calls, even for different methods. Using
`Store<Grain>` in one call can therefore fix storage in another.
Review does not predict the client's code. A reported dependency on
open arguments is a reason to inspect the original clients, not a
guarantee that every remaining combination is admissible or that an
empty store ran a disposer.

A recursive implementation can require a different associated type
at each level of an unknown receiver. Even a single call can double a
type repeatedly when several parameters must agree. Several small
calls can also require many combinations of bindings for the same
parameters. Review stops rather than returning a partial list if the
search exceeds its shared budget of 65,536 nodes or 128 levels of
type nesting. The same budget covers type arguments, concrete call
edges and specialized worker frames. For example, two recursive calls
can generate every permutation of a single selected tuple.
Narrow the receiver or review the implementation separately.

A difference returns status 1
and blocks application; rejection or stale inputs return
2. A successful comparison does not qualify a new SDK, prove native
behavior or test a foreign implementation. Run the original clients on
both builds. Give `migrate` the physical package directory, not a path
through a symlink. For example, `cd project && pwd -P` prints the path
to review on macOS and Linux. Use direct files and relative source
dependencies inside the package; external SDK modules are read-only.
Each file replacement is atomic, but there is no transaction across
files. Other draft pairs still require manual migration.

## Disambiguate signed members

In a membership test, keep a plain list such as `[5 -2]` or separate
**all** members with commas: `[5, -2, 9]`. Draft 522 could read
`[5 -2, 9]` as `[3, 9]` even though `[5 -2]` tested for 5 and -2.
If you want subtraction, write `[(5 - 2), 9]`. Check the answer at
5, -2 and 3 before choosing. The rule also applies in static conditions.

## Start with one entry

Use [Writing Vive](agent-guide.md) for current syntax. Write indented
blocks, declare the inputs and results of each function, and mark the
entries other files need with `pub`. Select imports explicitly when
names overlap. Check which file supplies each procedure, signature and
catalog member.

If a public fragment used `syntax worker=amount`, make the worker a
required input to `AddWith`. Keep the supplier’s choice in the body of
`Add`. The first call below selects the file’s `amount` and the second
selects the caller’s local worker.

<!-- vive:check -->
```vive
fn amount():word => 77

pub fragment AddWith place dst syntax worker
  dst +%= worker()

pub fragment Add place dst
  expand AddWith dst amount

pub fn main():word
  amount := fn():word => 7
  total := 1
  expand Add total
  expand AddWith total amount
  return total
```

Save this as `example.vive`. With the [installed compiler](../python/README.md),
run both paths. Look for 85 in `result` from `vive run` and in the first
row’s `word` from the executable. In a checkout use `./vive` in place of `vive`.

```sh
vive check example.vive
vive run example.vive main
vive build example.vive --entry main -o example
./example
```

In Surface, `a-b` is subtraction. Put backticks around a whole name
component containing a hyphen wherever you declare or use it. Suppose
`layout.vive` declares ``pub type `Lane-2` = u8``. After `import layout`,
use `` layout.`Lane-2` ``. To use a shorter name, write
``import layout (`Lane-2` as Lane)`` and use `Lane`. `Lane_2` is
a different name. Open interface methods and `codes` members require names
without hyphens. A code family can have a name such as `` `Sale-Prices` ``.
Keep filenames and external symbols unchanged. The command
`vive signature main.vive --entry layout.count-rows` takes the raw
entry name and shows a call such as ``expand layout.`count-rows`(dst, x)``.

When updating a template, pass names that belong to the caller as
`syntax` inputs. Give private bindings a `local` declaration. Put
`..body` where the caller’s block should execute, including when one
fragment forwards it to another. Check nested static rows with distinct
values for each column. A type, a field and a worker can have the same
spelling and different meanings.

If a saved `template` promise lists an input as `catalog`, `field` or
`fragment`, [review the promise again](../core/design/packages.md#pin-a-public-promise).
The mode is now `syntax`. One argument can supply both a label and
the name of a declaration. Test each documented use before replacing
the saved approval.

For a jump to a caller label, assemble the name at the call.
Change `expand Jump(ready)` and `goto {prefix}_next` to
`expand Jump(ready_next)` and `goto target` with `syntax target`.
In a logical body, give a generated private label a literal prefix.
For example, use `next_{key}` at both the jump and the definition.

If a fragment uses record fields to name the caller’s places or labels,
move the opening to the call. Change `expand Choose(Selection)` and
`static for tag in rows(..)` to `expand Choose(Selection(..))` and
`static for tag in rows` with `syntax rows`. Keep the opening in
the template if it only needs the layout to select `receiver.{tag}`.
Check generated signatures when a family uses field names as types
or workers. [Override the opening](../core/design/packages.md#use-a-published-template)
to select the caller’s names.

If a draft uses `expand` to insert rows in `static codes` or
`static table Name =`, write the rows directly or loop over the
collection with `static for`. Put the declaration in a family to
share the generator. Replace `std.catalog_rows.TextRows` with
[a byte cell in the loop](../core/design/packages.md#derive-a-lookup-from-several-code-families).

## Choose which inputs can be omitted

In a public family or fragment, an omitted argument can use a literal
value or an earlier input. For example, keep `syntax rows syntax count=rows.len`.
Pass a worker, type or label explicitly, as with `AddWith` above.
If a draft used `x:T` and `syntax T=word`, write `x:word` for a fixed
type or require `syntax T` to let the caller choose. Replace a constructed
name like `x:Lane_{kind}` with `x:T` and pass the whole name `Lane_Blue` for `T`.

If a public default used `amount:word=book::Tier-1`, name the
selected member first. Use
`syntax book, syntax tier=book::Tier, amount:word=(tier-1)`.
If `Tier` is 5, the default amount is 4.

If a draft used `fn price(base fee:word=1)`, decide whether `base` is
required. Write `base:word fee:word=1` to require it, or
`base:word=1 fee:word=1` to give both inputs a default. With
`places: word`, `fn price(base, fee=1)` keeps `base` required.

Check calls that use `price(..)`. Bare `..` forwards only required
inputs. Write `price(base, fee)` to pass the caller’s own `fee`.

## Update calls and numeric conversions

Remove a trailing `?` from an ordinary expression or call statement.
A refusal already reaches the active handler or the procedure’s refusal
exit. Use `match try read(input)` to handle both exits. A successful
call can return a variant tagged `Err`.

Keep `?` on vacant slots and explicit refusal edges. These include
`invoke`, primitive instructions, resident edits and patterns that
extract one variant arm.

If a draft used `Tiny(n)?` to narrow a field, write `Tiny(.(n))`.
The field supplies the destination type, even if that type is private.
Apply the conversion to each operand that needs it. Use a named
constructor if the destination type is unknown. Test the last value
the field can hold and the first value it refuses.
[Field conversion example](../surface/spec/SPEC.md#contextual-construction)

For `record Box<T> item:T derive copy forget` and `x:f64`,
`[Box(.(x)), Box(1)]` fails because the integer literal leaves the
conversion target open. To select a word, write `[Box(word(x)), Box(1)]`
or `[Box(.(x)), Box(word(1))]`. Without another type hint,
`[Box(.(x)), Box(1.0)]` holds `Box<f64>` values and can select
a different worker. For a plain literal, write `7` in place of `.(7)`.

A conditional mask supplies a word in a `static` calculation. For
`codes Flag = Low=0`, `u8(255) +% maskof(Flag,Low:true)` gives 256.
Use `u8(maskof(Flag,Low:true))` as the second operand to keep byte
wrapping and pass a byte to a worker.

For `id(.(n)) in 0..=7`, give the conversion a type. Write
`id(word(n))` to keep the previous word worker. A typed interval
bound can set the width, as in `id(.(n)) in 0..=u8(7)`. With
`u8(0)..=word(7)` the common width is `word`. Write `id(u8(n))`
to keep the byte worker. These limits also give `255 +% 1` a word
result of 256. Write `u8(255) +% 1` to wrap to zero. For a literal
or quoted set, type the subject directly. Its type selects the
worker before comparison with the set values.

For `fn ask<T>(x:u8):T`, neither `u8(n)` nor `.(n)` as the input
chooses `T`. To keep the word worker with bare bounds, write
`ask<word>(.(n)) in 0..=7`.

A client expands a public fragment when it uses it, even from a `.vpkg`.
If the conversion is in the fragment body, edit the provider's source
and [repack it](#rebuild-packages-and-proofs). Build the client with
its saved approval to check that the worker still requests the same grants.

## Forward a declared frame

In a Surface call, `%Rate` forwards a frame the caller declares
or captures. It passes the original places even when a local
shadows a member. Re-exporting a frame under another name
preserves its identity. A second layout with the same members is
a different declaration.

If the compiler reports an unbound frame, check what the callee
expects. For ordinary parameters or fresh results, name the
individual places in declaration order. In the frame’s defining
file, `invoke pay(bill, rate, unit)?` can supply individual slots
where `pay` takes `bill` and `%Rate`. If another file defines
the frame, forward the original frame. Exposed labels alone
cannot supply that storage.

If you call a worker in another file, check who defines the frames
at each position. When the field identities differ, your file must
define every frame involved at that position. This lets you lend
your own members to ordinary parameters. It also lets you pass
individual places or another of your own bound groups when the
worker requests a frame your file defines. Importing or re-exporting
a frame gives no such permission. Older compilers could refuse a
scalar edit that worked through an array element.

For an ordinary parameter, `..` uses the visible place with the
same name. When `..` covers a whole grouped parameter, it
forwards a frame bound by that same declaration. If a positional
argument covers part of the group, `..` uses the remaining
members’ individual names in the caller’s scope.

To supply a different bound group, write its own marker if the
callee accepts those places. The
[vector implementation](../core/std/sequence.vive) uses
`invoke seq_grow(%Vector)?` because the receiving declaration
takes `%Deque`.

A marker selects the original places. Each parameter determines how
the worker receives its argument. Value arguments are read in order,
including across the arms of `invoke parallel`. Editable arguments,
loans and grouped storage keep their usual access and lifetime rules.

In the [worked example](../surface/SYNTAX.md#pass-a-bound-storage-frame),
`invoke add(%Pair, change(edit left), out)?` now gives 4, just like
passing `left, right` individually. An earlier build could read
`left` after `change` and give 103. To keep 103, write
`k := change(edit left)` before `invoke add(%Pair, k, out)?`.

Passing a captured place to a plain physical parameter such as
`n:word` in a `proc` lends its storage. A stored method now
needs a writable receiver to do this in `invoke parallel`,
just as in a direct call. If the worker only reads the input,
declare `view n:word` or `val n:word`. For an edit, keep the
writable receiver. If a worker takes both a scalar value and a
group that edits the same place, the compiler may report a
repeated argument. For a word named `cash`, write `prior := cash`
first and pass `prior` for the value. See the
[captured calls](../core/tests/integration/source_forms/frame_places/inputs.py).

## Replace an opened record or variant

When `with edit` or `with move` detaches a record or variant’s fields,
its whole place stays reserved until the scope closes. An earlier draft could lose a
replacement when it packed the fields back. It could also let a field
read and a whole-record read see different values through one name.
Use a fresh place for the replacement, including when an alias, call
result, `return` or `fail` would write the opened place.

If the scope needs the new values, update its fields.

<!-- vive:check -->
```vive
record Pair a b:word derive copy forget

pub fn revise(edit seen:word, ready:bool):word
  row := Pair(3,4)
  fresh := Pair(7,8)
  with edit row as left right
    left right = fresh.a, fresh.b
    seen = left
    guard ready
  return row.b
```

Here `seen` becomes 7 on either exit. To keep using the old fields
until the scope closes, move the replacement out. Remove the
`left right` assignment and add `row = fresh` just before
`return row.b`. Then `seen` becomes 3 on either exit. Both versions
return 8 on success and can satisfy the same saved approval.

When a worker produces the replacement, keep the parent's type on
the new local. For a parameterized record, write `let fresh:Pair<u8>`
then `fresh = invoice(edit fee,1)`, or use
`fresh := invoice<u8>(edit fee,1)`. Inferring the type with
`fresh := invoice(edit fee,1)` can select a word worker even if
you can copy all its fields.

If you opened a record with `with move` only to pack its fields back
and then move the record, use `with edit` instead. Move the record
after the scope closes.

### Keep a result on refusal

A consuming `with move` can restore the opened place on refusal.
To publish a new value in that place, move the call or explicit exit
after the scope if it can wait.

If the call must stay inside, declare a separate destination of the
same type before opening the record. Here `invoice` supplies a pair
on both exits. On refusal, copy its fields into the open places.
A bare `fail` restores the pair with those values. On success,
return the replacement after leaving the scope.

<!-- vive:check -->
```vive
record Pair<T> a b:word derive copy forget

fn invoice<T:integer>(edit fee:word, ready:bool) -> reply:Pair<T> ! reply
  fee = T.bit_width
  if ready
    return Pair<T>(7,8)
  fail Pair<T>(9,10)

fn send(edit fee:word, ready:bool) -> row:Pair<u8> ! row
  row = Pair<u8>(3,4)
  let temp:Pair<u8>
  with move row as left right
    left = 4
    if !try invoke invoice(edit fee, ready, temp)
      left right = temp.a, temp.b
      fail
  return temp

pub fn revise(edit fee:word, ready:bool):word
  match try send(edit fee, ready)
    ok(p) => return p.a *% 100 +% p.b
    err(p) => return p.a *% 100 +% p.b
```

The call sets `fee` to 8. `revise` handles both exits and returns
708 when `ready` is true and 910 otherwise. In earlier drafts,
propagating directly with `invoke invoice(edit fee, ready, row)?`
inside the scope could restore `Pair<u8>(4,4)` and give 404.

## Separate result destinations

A Surface result row can write a place once on each exit. Replace
repeated destinations, including aliases and writes to a whole
record and one of its fields. Keep the type of each original place
when choosing a temporary. A discarded result (`_`) can lose the
type that selected a worker or drop a write you need on refusal.

Suppose an older caller used `paid paid = debit(edit fee, ready, 1)`.
Here `first` is delivered on either exit and `second` only on success.
Keep the first result in `paid`. Assign the temporary to `paid` only
after the call succeeds.

<!-- vive:check -->
```vive
fn debit<T:integer>(edit fee:word, ready:bool, value:T) -> first:T second:u8 ! first
  fee = fee +% T.bit_width
  if !ready
    fail value
  return value, 2

pub fn settle(edit fee:word, edit paid:u8, ready:bool):word
  let next:u8
  paid next = debit(edit fee, ready, 1)
  paid = next
  return word(paid)
```

Starting with `fee = 0` and `paid = 7`, the call adds 8 to the fee
and leaves `paid` at 2 on success or 1 on refusal. Replacing the
original row with `_ paid` selects the word worker, adds 64 and
leaves `paid` at 7 on refusal. Adding `<u8>` to that call restores
the fee of 8. The first write is still lost on refusal. All three
rewrites can satisfy the same saved approval.

If different arms publish different positions on refusal, write a
statement match and assign separately in each arm.

## Separate mode words from names

In an unfinished input group, a mode word before another input can
silently look like an extra parameter. For a four-place signature use
``signature Pair text `view` pattern needle``. For three places with
two read-only inputs use `signature Pair text, view pattern needle`.
Check the parameter count, order and modes before updating callers.
A lone `view:Group` still names a place.

## Keep the intended arithmetic width

A vacant `let n` uses its own `places` default, falling back to `word`.
Some drafts grouped it with the next local while lowering. An unrelated
declaration could then select a different implementation of a generic
worker. Write `let n:u8` or `places n:u8` to select an eight-bit
result. Compare the selected worker before updating a saved contract.

If one arm of a value match supplies a byte, check the arithmetic and
generic calls in the other arms. Even with a word destination, `255 +% 1`
can wrap at byte width. Use `word(255) +% 1` to get 256. For a generic
`debit<T>(n:T):T`, use `debit<word>(.(n))` to keep the word worker.
A byte conversion might refuse at 300 before the call makes its edit.
[Selecting a value](../surface/SYNTAX.md#get-a-value-from-a-match)
works this way in declarations, assignments, returns and failure results.

If one match arm supplies `true`, even inside `if p then pick() else true`,
another arm's `pick()` can select `pick<bool>()`. This also applies
to a word destination or a call that lends its result. In a tuple,
`i, (if p then hold(pick()) else true)` can select the Boolean
worker in `j, pick()` if that result is retained. A discard cannot
supply that evidence. Pin `pick<bool>()` to keep the Boolean worker
or `pick<word>()` to keep the word worker. Check the fee even if
the client's saved approval still matches.

The same rule applies when `_ := match ...` discards the only result.
If `rate(edit paid)` depends on a peer's `u8(7)` for its width, write
`rate<u8>(edit paid)` to keep the eight-bit worker. Moving that peer
to the first arm does not supply a type argument.
Check inside nested `if` expressions too: a range that excludes zero
cannot determine a width for an alternative that includes `false`.
But if `rate(edit paid, r)` already fixes the worker from `r:Band`,
widening the choice to `word` does not change that worker. Likewise,
`if p then pick() else true` can fix `pick<bool>()` within one arm
without using the other arm's discarded value.

In a discarded `Pair(rate(edit paid) +% u8(1), 1)`, the byte operand
fixes the eight-bit worker. A peer may still give the second field a
type. Replacing `u8(1)` with `1` leaves the first calculation at its
`word` default. If a peer would narrow it, name the worker explicitly.
In `(rate(edit paid) == u16(5)) +% 1`, the comparison selects the
16-bit worker regardless of the width of the sum. An interval test such
as `rate(edit paid) in u16(0)..=u16(7)` also selects 16 bits.

For `[rate(edit paid), u8(1)]` opposite a stored array of words,
the second element does not pin the first worker. Explicitly request
`rate<u8>(edit paid)` for an eight-bit charge or `rate<word>(edit paid)`
for 64 bits. Apply the same check to two fields that share a parameter.
An anonymous conversion can pass its target to the expression inside it.
For `.(rate(edit paid) +% 1)`, choose the worker explicitly or write the
conversion type, for example `u8(rate(edit paid) +% 1)`.
The same rule applies when the inactive arm supplies a generic integer.
A floating target such as `f32` converts the completed integer instead;
it does not select a floating worker for an integer call.

Check calls through `place item = rows[index]` too. If only another
match arm selects the width of `item.rate(edit paid)`, write the
intended width, for example `item.rate<u16>(edit paid)`. Keep the
alias: replacing it with `rows[index]` could read a later index.

For `Twin<T>` with fields `a:T` and `b:T`, check what supplies `b`
in `Twin(rate(edit paid), ..)`. A fragment passed `seed:u8` as `b`
uses that byte, not a caller's unrelated `b:word`. If the other arm
contains a stored `Twin<word>`, write `rate<u8>(edit paid)` to keep
the eight-bit charge. Changing the caller's local cannot fix the call.
The range itself can supply a call. For `.(1, ..)` with the syntax
input `b` bound to `rows[0].rate(edit paid)`, pin the method at the
supply site, for example `rows[0].rate<u8>(edit paid)`. The omitted
field still runs and can change the fee.
An `if` **inside** the arm can determine the width: in
`if p then .(1, ..) else saved` with `saved:Twin<u8>`, the method
can use `u8` without another match arm. In contrast, passing the same
input through `relay<T:integer>(b:T):T` does not supply a width.
Pin the method even if another arm supplies a `word`.

With `_:word := match ...`, the same unpinned call now selects the
64-bit worker even beside a byte. Pin `rate<u8>(edit paid)` if the
eight-bit charge was intended. In `_ kept:word := match ...`, `kept`
retains the initializer, so a byte arm can still select a byte worker.

For a multi-result match, removing a result name can hide a change of
worker. In the [billing example](../core/tests/integration/source_forms/logical_calls/results.py)
the discarded third column used to select a byte inside a product.
`both<word,u8>(edit bill)` preserves the charge of 6408. Assigning
inside a statement match instead lets each arm choose independently
and charges 6464 on that path. Pinning only the other arm does not fix
the ambiguity. Check edits and refusal at both sides of a width boundary.

Suppose `r:Band` has type `range<1,31,u8>`. In a match assigned to
a word, `if p then r else (if q then true else 17)` cannot supply
`Band` to another arm because the range excludes 0. An open
`quote(edit paid, .(input))` can now use `word` and accept wider inputs.
Write `quote<Band>(edit paid, .(input))` to keep the earlier fee and
refusal behavior.

Given `record Cell<T> amount:T` and `x:u8`, a tuple arm yielding
`x, (if p then x else Cell(17).amount)` supplies a word in its second
position. A call returning `a b:T` in another arm can now select the
word worker in either order. Write `bill<u8>(4, edit paid)` to keep
the byte worker and its fee.

If only one arm yields a fresh pair such as `rate(edit paid), u8(7)`,
the byte in the other position cannot determine the result of `rate`.
Write `rate<word>(edit paid)` to keep a previously implicit word worker.

If a fresh tuple would keep loans with incompatible referents, choose
a receiving scalar type to read their values or specify a compatible
type argument on the worker that returns the loan.

If two forwarded calls share an open result position, one call can
supply the width of several results in the other. This can change
a worker's edits, refusal or required grants. Write the intended type
argument on each affected call and rebuild with the saved approval.

The arms of a value match must agree on the type of a discarded record,
array, slice, view or container. This includes the element type of a
discarded loan such as `&buffer<T>`.
Suppose `left<T>` returns `T, Cell<T>` and `right<U>` returns
`u8, Cell<U>`. With `a:u8`, assigning `a _ = match k` can select
`right<u8>` even if the earlier worker used `word`. To keep the
two widths and their fees, move the assignment inside both arms.

```vive
let a:u8
match k
  true => a _ = left<u8>(edit fee)
  false => a _ = right<word>(edit fee,1)
return word(a)
```

If the workers return `T[]` and `U[]` from array inputs, the same
statement match can keep both element widths. With the signatures
in the [window example](../core/tests/integration/source_forms/logical_calls/windows.py),
call `left<u8>([3], edit bill)` and `right<word>([4], edit bill)`
in separate arms to keep the fees of 8 and 64.

In a new tuple, `word(70000), Cell(u8(3))` can select a byte worker
returning `T, Cell<T>` even though the first result widens to a word.
Write `pair<word>(edit fee)` if both the fee and the cell should use
word width. A stored `Cell<u8>` keeps its type.

Check the charges and refusal behavior even if a saved approval still
applies. Beside `pay(edit n, u8(1)), Box(1)`, for example, write
`ticket<word>(edit n, 2)` to keep an earlier word fee.

With `x:word` and `x _ = match tag`, an arm yielding
`rate(edit fee, .(n)), Cell(1)` opposite a worker returning
`T, Cell<T>` can use the declared word width for the conversion.
In a fresh match, write `rate(edit fee, word(n)), Cell(1)` to keep
the word fees on both arms. Removing the conversion can select narrower workers.
A separate field with type `u8` still selects a byte worker for a result
linked to that field. A checked byte conversion refuses inputs above 255
before that worker runs.

For predicates `p` and `q`, use `p != q` to keep a Boolean result.
Both operands run once in written order. For odd parity use
`(p ^ q ^ r) != 0`. Rewrite `back ^= mixed` as `back = back != mixed`.
For an indexed update, [name the place](../surface/SYNTAX.md#name-a-place-and-choose-its-lifetime)
with `place cell = flags[next(edit i)]` and write `cell = cell != mixed`.
Each index runs once in written order.

A Boolean destination could also select the workers for the operands.
For `pick<T>(n:u8):T`, rewrite `bit:bool := pick(x) ^ pick(y)` as
`bit := pick<bool>(x) != pick<bool>(y)`. In a parity test, give each
such call `<bool>`. Comparing the XOR with `0` can select `word`
workers and change both the fee and the answer.

One known operand suffices in a comparison. For `p:bool`, both
`p != pick(y)` and `pick(y) != p` now call `pick<bool>`. To keep
an earlier integer worker, write `pick<word>(y)` or compare with
`word(p)`. Check the grants for the worker you intend to call.

`flag := p ^ q` stores a word. If `p` and `q` differ,
`u8(255) +% flag` gives the word 256. With `flag := p != q`,
it gives the byte 0. A generic call can select a different worker
in each case. [Integer width rules](../surface/spec/SPEC.md#fixed-integers-and-ranges)

An older `.vpkg` can keep the private worker chosen by the previous
compiler. Rebuilding the provider can change the fee even when the
caller's saved approval still matches. To keep calling `fee<bool>` for
two predicates, replace `fee(p ^ q)` with `fee(p != q)` in the provider.
[Repack it](#rebuild-packages-and-proofs) and check the amount the caller pays.

A quoted byte sequence has the same `word` length and stride as a named
one, including in `static` calculations. When `n:u8` is 255,
`n +% "A".len` gives 256. To wrap at
eight bits, write `n +% u8("A".len)`. If an earlier call used the word
worker on that wrapped sum, write `bill<word>(word(n +% u8("A".len)))`.
If the checked conversion removes a required `withoutRefusal` promise,
declare `static length := u8("A".len)` and pass `word(n +% length)`.
Check the worker’s grant as well as its result. Use `i8("A".len)` for
a signed byte operand. These conversions refuse an out-of-range value.

Check static calculations involving a predicate and a typed integer.
`static key := min(true +% 255, u8(7))` gives a byte of value zero.
To keep the word sum of 256 and a word result of 7, write
`min(word(true) +% 255, u8(7))`. The result type can select a different
generic worker even when the value stays the same.

For a worker `byte(x:u8):u8`, check any catalog index or fee that
depends on a sum with `byte(.(n))`. The input conversion alone no
longer widens the sum. Write `word(byte(u8(n))) +% 1` to add in
`word`. To keep a specific worker for the sum, name its type
argument, for example `fee<word>(sum)`.

A typed field in either arm of a [choice](../surface/spec/SPEC.md#resolved-frame-calls)
can set the width of a literal expression in the other arm.
Given `record Pair<A,B> first:A second:B derive copy forget` and `x:u8`,
`if on then Pair(255 +% 1,3) else Pair(x,4)` wraps the sum to 0 when `on` is true.
To keep a 64-bit sum of 256, write `Pair(word(x),4)` in the second arm.

For `x:u8` and `fn gate<T>(v:T):T => v`, `gate([x])` selects
`gate<u8[1]>`. If `read` takes a `u16[]`, `read(gate([x]))` fails.
Write `read(gate([u16(x)]))` to select the wider worker.

If every arm of an `if` or value `match` lends, an inferred result
requires compatible referents. With `a:u8` and `b:u16`,
`x := if flag then &a else &b` fails. Write
`x:u16 := if flag then &a else &b` to keep the draft's `u16` snapshot.
Choosing `word` can change a later generic worker and its required
grant. When the referents already agree, taking a snapshot can release
a fresh owner at the arm exit, before the next call.

Suppose `level` has type `range<3,7,u8>` and `flag` is Boolean.
In `v := if ready then 3 else (if p then &flag else &level)`,
neither loan supplies a type that admits both ranges. Declare `v:word`
to keep a word result or use `u8(3)` to supply an eight-bit width.
If an open call occupies the first arm, write `issue<word>(edit fee, .(n))`
to keep the word worker and its conversion bounds.

The same ambiguity can occur in a fresh pair. Suppose one arm gives
`3,(if p then true else &level)` and a call in the other returns
two values of the same open type. To keep a word worker, name its
`<word>` specialization. When discarding the second result, you
can also declare `let price:word` and assign to `price _`.

Suppose `pick<T>` mentions `T` only in its result. If a match has
no other way to determine `T`, write `pick<word>(edit fee)` to
keep the draft's word worker and price.

Check the units, read type and write access of a [byte view choice](../surface/spec/SPEC.md#lending-bytes-to-a-call).
For `a b:bytes` and `row := if flag then a else b.u16le[..]`,
keep the expression and declare `row:bytes` for raw byte reads or
`row:bytes<u16le>` for two-byte little-endian reads. For eight-bit
arithmetic, declare `row:view<u8>`. A different read type can select a different
generic worker. To reborrow a fresh packed selector as raw bytes,
write `b.u16le.bytes`. To keep a cut while changing its packed format,
use `row:bytes<u16be> := b.u16le[..].bytes`. The cut still counts
complete little-endian cells. When selecting two writable byte views,
choose a shared result such as `row:bytes` if you also need to read
the parent while using `row`. For `a:view<u16>` and
`b:mutview<u16>`, use `row:view<u16> := if flag then a else b`.
For `a b:u16[2]`, change `row := if flag then a else b[..]` to
`row:u16[] := if flag then a else b[..]`, or cut both arrays.
`rows[i].cells[..]` also selects a shared view when `rows:view<Row>`
and `cells` is a fixed array field of `Row`.
Both arms must allow writes to select a writable result. For a
`cells:u16[2]` field in `Row` and `edit rows:mutview<Row>`, write
`edit rows[i].cells[..]` to match a named `mutview<u16>` arm.
A `mutview<u16>` destination can also request this edit.

If `pick(&row)` returns a loan and `use` takes `&u8`,
`use(pick(&row), advance(edit row))` refuses the overlapping edit
even when `pick` infers its result type. Write `saved:u8 := pick(&row)`
and then `use(saved, advance(edit row))` to lend the earlier byte.

Given `fn first<T>(a b:T):T => a` and `ready()` returning `bool`,
`first(ready(), 1)` fails even when the destination is a `word`.
Write `first(ready(), true)` to select `bool` or
`first(ready(), word(1))` to select `word`.

## Check library predicates

Standard library predicates such as `is_empty` from `std.vector` and
`contains` from `std.map` return `bool`. Use them directly in a condition.
To keep a `word` worker or a 64-bit calculation, convert the predicate
**before** the call or operation.

<!-- vive:check -->
```vive
import std.vector as vec

fn price<T>(x:T):word => 20
fn old_price(x:word):word => 100 + x
bind price<word> old_price

pub fn main() -> current previous small wide:word
  using xs := vec.init<word>(0)
  empty := vec.is_empty(xs)
  guard empty
  a := (255 +% empty) +% u8(0)
  b := (255 +% word(empty)) +% u8(0)
  return price(empty), price(word(empty)), a, b
```

Expect 20 from `price<bool>` and 101 from `price<word>`. The last two
results are 0 and 256. In `a`, the typed `u8(0)` gives the sum its
eight-bit width. Converting `a` afterward leaves it at 0. In `b`,
`word(empty)` makes the first sum a word. In physical Core, receive the
predicate in a `bool` slot and use `bool-word` when you need a word.

Rebuild packages that share an updated standard module together.
Different imports can reach the same module indirectly. An archived
copy can conflict with the installed module even if your program
never calls the changed predicate. Review the new package
contract and check the arguments to foreign calls. Two private workers
can pass different values to the same approved external function.
An unchanged approval or C header alone does not guarantee the same
results or effects.

## Replace erased type parameters

Each type parameter of a `type` alias must occur in its expansion.
`type Count<I> = word` fails at declaration, even if it is private or
unused. Follow any aliases on the right. A record or variant keeps
all its type arguments, even if its fields do not use them.

If the count itself should identify the element type, use a record.
If only the operation needs that type, pass the count as a `word` and
give the type at the call. Here `storage(n)` infers `u16` from
`Count<u16>` and `size<word>(n.items)` uses the same count with
word-sized elements. Expect 2 and 8 bytes.

<!-- vive:check -->
```vive
record Count<I> items:word derive copy forget
fn size<I>(items:word):word => items * sizeof<I>()
fn storage<I>(n:Count<I>):word => size<I>(n.items)

pub fn main() -> narrow wide:word
  n := Count<u16>(1)
  return storage(n), size<word>(n.items)
```

For a borrowed view or an external scalar input, keep the underlying
input type and specify the type argument at the operation.
[Rebuild the package](#rebuild-packages-and-proofs) even if the erased
alias was private. If the public interface changes, check its generated
header and [review saved approvals](../core/design/packages.md#pin-a-public-promise).

## Distinguish refusal from a trap

Choose the integer policy the caller relies on. Checked overflow refuses.
Wrapping arithmetic keeps the low bits. With `[trap]`, failed integer
operations and conversions fault after cleanup and bypass `on fail`.
Bounds checks still refuse. Use `fail` for an intentional refusal.

Test boundary inputs, including zero, the largest value and the first
out-of-range index. Compare the return status, outputs, writes made
before failure and ownership on each exit.

If the host supplies disposers, compare their call order too. Suppose
you register `using first` then `using second` and open `first` with
`with edit`. On a fault, draft 491 could release a field of `first`
before `second`. Vive 1 keeps the [reverse registration order](../surface/spec/SPEC.md#scoped-disposal)
for plain `using` owners still in the caller. A faulting callee releases
the owners transferred to it first.

## Keep packed offsets in the same units

In draft 491, `src.u16le[i]` reads at byte offset `i`. In Vive 1 that
spelling reads at byte offset `2*i`. Write `src.u16le[@i]` to keep a
byte offset. On `hex:00010203`, `src.u16le[@1]` returns 513 and
`src.u16le[1]` returns 770. Check [the units of each window and
index](agent-guide.md#know-the-unit-of-every-index) on reads and writes.

## Check native input modes

In `use(row, advance(edit row))`, the first input sees the row before
the edit. To read the changed row, write `tick := advance(edit row)`
first, then `use(row, tick)`. The same rule applies to fields and
generic inputs.

For a result call to a physical `proc`, mark the place `edit` to write
back changes or `move` to transfer it. Carry that permission through
forwarding helpers. Use `&x` to lend storage and `val` for a private
copy the callee can edit. Check the lifetime of each returned view and
the finalizer of each transferred owner.
[Call rules](../surface/spec/SPEC.md#pass-arguments-and-receive-results)

## Keep a draft C interface

Save the old headers and a client that uses them. If a C entry used
separate words for a tag and payload, write a wrapper with those inputs
and outputs and select its [export name](../surface/BUILDING.md).
Compare symbol names, field layout, input modes and failure behavior.
Build and run the client against the new headers and library.

## Rebuild packages and proofs

Set `language = "1"` under `[package]` in each source manifest.
Format 11 rejects all earlier `.vpkg` files before checking the
client’s saved approval. A format 10 supplier can contain a call that
bypassed a frame’s owner. Rebuilding it from source now reports
`frame mismatch` at that call. Use an operation published by the
frame’s supplier, or copy an exposed word with `own := n` and pass
`own`. See the [ownership examples](../core/tests/integration/source_forms/frame_places/ownership.py).

A format 8 supplier can retain an incorrect
width in a generic tuple match, even behind a private worker. In
[the linked predicate example](../core/tests/integration/source_forms/logical_calls/results.py),
the corrected worker uses `u8` in either arm order. At 256 it charges
808 and refuses. An earlier worker could charge 6,464 and succeed.
To keep the wider behavior, select `<word,word>` explicitly.
If an anonymous conversion such as `.(n)` has no typed peer,
name the intended type, for example `u8(n)`.

Check [frame forwarding](#forward-a-declared-frame) in shared methods,
including nested captures and calls with indexed edits. Suppose a
method captures `%Rate` with both members set to 1. A worker
charges 100 times the rate plus the unit and refuses equal
inputs. With locals named `rate` and `unit` holding 5 and 9,
`invoke debit(edit rows[0], %Rate)` charges 101 and refuses.
An earlier build could charge 509 and succeed. The index may use
a local while the marker still passes the captured members.

Warm caches, whole or single-entry approvals and the source reader
can all agree on that wrong choice. On an affected compiler, give
the locals distinct names and pass the intended operands individually.
A scalar edit or explicit type arguments cannot fix nested captures.
On the corrected compiler, keep the marker to pass the captured
frame. An unbound marker in older source could edit an outer
place hidden by a local. Check which storage changes on both
exits. See the [shared method examples](../core/tests/integration/source_forms/logical_calls/places.py).

Review imported frames that pass private storage to a worker
taking a reference, slice or view. An older compiler could let
an importer read a hidden field or edit its elements through an
implicit loan. An edit could survive even when the worker
refused. These calls now fail the frame identity check. Use a
[supplier operation](../core/tests/integration/packages/import_types.py)
that takes the original frame and lends its own storage.

Check physical inputs supplied by `..` or a record range such
as `..price`. With `place base = price.base`, forwarding
`base` to a plain `proc` parameter lends `price.base`. An
earlier range could pass a copy, charging the old amount after
another argument changed it. The worker’s edits could also be
lost on either exit. To keep the original storage on either
compiler, pass `base` or `price.base` explicitly. An ordinary
range uses the same loan rules as the named argument. If
`show(stock)` would copy an owned buffer, `show(..)` also
refuses. Write `show(&stock)` to lend it. Use an explicit
borrow when a result must refer to that field. An explicit
`&base` can prevent a later argument from editing `base`.
See the [projected inputs](../core/tests/integration/source_forms/frame_places/inputs.py).

Review [indexed inputs](../core/tests/integration/source_forms/logical_calls/places.py)
in complete calls. Consider a `proc write` that takes an
unmarked physical `rate:word` and keeps it on both exits.
The earlier rule read a copy in
`invoke write(rows[i], delta)?`. The new rule saves the
coordinate and opens the cell after evaluating the inputs.
`place rate = rows[i]` saves the coordinate at the binding.
Passing `rate` or `..` then selects that same cell. A later
argument can change its contents, pay a fee or replace the
storage before the worker starts. If the selection fails, the
caller retains completed edits and charges. If the worker
starts, its edits reach the cell on success and refusal.

To keep the earlier snapshot, write `prior := rows[i]` and
pass `prior`. Evaluate earlier inputs first if they have effects.
For a word, `word(rows[i])` reads the value at its argument
position. A `val` formal also takes a value. To request
writeback on either compiler, declare `edit rate:word`.
The compiler rejects unsupported indexed edits, including
conflicting loans. Recheck [proof coverage](../core/design/checked-declarations.md#check-proof-coverage)
when a call gains writeback.

Check `..` between groups in `edit.call`, `split.call` and
`ranges.call`. In the [handler example](../core/tests/integration/source_forms/logical_calls/results.py),
`edit.call(fee, rows, 0, %Pay, .., lo, hi)` passes the two
members of `%Pay` and fills the gap with `middle`. An earlier
build used the local `b = 9`, charged 12,945 and succeeded.
With `middle = 0`, the worker charges 12,045 and refuses.
Write `middle` in place of `..` to select it on either compiler.

Start with suppliers that have no dependencies. From reviewed source,
run `vive package pack DIR -o NAME.vpkg` with the original `--body`
selections and native inputs, or obtain a new build from the supplier.
Inspect `vive package contract NAME.vpkg --entry NAME` for each entry
you rely on. Check its effects and test the actual fee. Rebuilding can
select a different arithmetic width even if a saved approval still
matches. [Make the width explicit](#keep-the-intended-arithmetic-width)
when needed and repack the supplier. Once its behavior is correct,
rebuild its consumers in dependency order, keeping their existing
approvals. If a promise fails on the new archive, review the changed
contract before deciding whether to replace the promise. Format 11
preserves the saved approval schema and the native calling convention.

Before repacking, [review receiver and interface bindings](../core/design/packages.md#review-procedure-obligations).
An exact binding for the outer tuple wins. Otherwise a forwarded
worker can select its own specialization. To keep the earlier body,
give it a separate name and bind the receiver to that worker.
The [fee example](spec/CHANGES.md#check-the-worker-behind-a-binding)
shows why both exits matter even if an approval still matches.

Review exports, grants and any minimum compiler version using
the [package guide](../core/design/packages.md#choose-a-language-and-compiler-release).

On [`conflicting compiled application`](../core/design/packages.md#what-the-compiler-reuses),
repack the affected dependencies with matching method bindings. For
example, a library used the default for `Rate<word>`. If you add
`bind Rate<word> flat`, rebuild that library against the new binding,
even if the call is in a private worker your program never uses.
Refreshing the lock or changing an approval leaves the archived selection intact.

If suppliers disagree on bindings owned by a shared declaration,
rebuild the dependencies that carry it together. Two archives can
disagree even if the program never calls either of them. A new
specialization in just one copy also counts. See the
[example with an earlier fee](spec/CHANGES.md#rebuild-overlapping-suppliers-together).

Drop `--no-summaries` from pack commands. Each worker keeps its
issued call summary even when supplied as an object without its body.
If two suppliers disagree on effects, choose one definition and repack
both. A compiled reader could already have
[omitted a bounds check](spec/CHANGES.md#keep-the-facts-used-by-compiled-callers)
based on the earlier worker’s guarantee.

An earlier build could embed one implementation in a native caller
and select another elsewhere. The compiler refuses such an overlap.
If you can share that implementation, repack each listed supplier
with the exact `--body` argument in the diagnostic. [Carry it through each relay](spec/CHANGES.md#use-one-implementation-throughout-a-build).

If a procedure takes a mutable slice, inspect the bindings under its
public name. [Review the affected standard methods](spec/CHANGES.md#review-mutable-slice-approvals).
Removing an override to make an earlier approval match can change
which worker runs. Earlier native approvals could also omit the
public slice callee from `operations`. Check [which native symbols
it can call](../core/design/packages.md#review-native-authorities)
and the effects on both exits before renewing `providers`. Review
any earlier binding list that included generated closure receivers.

When refreshing a [public promise](../core/design/packages.md#pin-a-public-promise),
check the input and result types in `frame.logical.slotTypes`. If a slot
names an alias, check its definition in `referencedTypes` too.
Save the output of `vive package contract DIR --entry NAME` to a separate
file. Check `providers` for the native authorities the worker needs.
An older `specializations` promise is refused as an unknown field,
even if marked partial.
Review what it selected before replacing it. Publish and pin the data
or declaration you rely on. For example, `pub import rates (Key as Price)`
lets you inspect and save the `Price` catalog used by `Price::Fee`.
For a re-exported callback signature `Selected`, request `--entry Selected`.
If `Selected` names an interface, `--entry Selected_get` reports its
`get` method.
These promises describe what the package publishes. Pin the dependency
revision if you also need its exact implementation.
From a package directory, run `vive check .`, `vive test .` and
`vive build .`.

Check the procedures you rely on with the
[proof coverage command](../core/design/checked-declarations.md#check-proof-coverage).
Use the [Lean proof tools](../proofs/lean/tools/README.md) to revisit
saved claims against the new checked bodies. A successful build alone
doesn’t establish the same observable behavior or proof coverage.
