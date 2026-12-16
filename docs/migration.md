# Update a draft program for Vive 1

Update draft sources by hand. Start with a copy and keep the original
compiler, dependencies, inputs and expected outcomes available. The
[edition record](spec/CHANGES.md) lists the changes since each draft.
The [1.x compatibility policy](spec/CPU.md#compatibility-policy) begins
with language 1.

## Start with one entry

Use [Writing Vive](agent-guide.md) for current syntax. Write indented
blocks, declare the inputs and results of each function, and mark the
entries other files need with `pub`. Select imports explicitly when
names overlap. Check which file supplies each procedure, signature and
catalog member.

A fragment can take a worker as a syntax input. Here the first call
selects the file’s `amount`. The second selects the local worker.

<!-- vive:check -->
```vive
fn amount():word => 77

fragment Add syntax dst syntax worker
  dst +%= worker()?

pub fn main():word
  total := 1
  expand Add total amount
  amount := fn():word => 7
  expand Add total amount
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

When updating a template, pass names that belong to the caller as
`syntax` inputs. Give private bindings a `local` declaration. Put
`..body` where the caller’s block should execute, including when one
fragment forwards it to another. Check nested static rows with distinct
values for each column. A type, a field and a worker can have the same
spelling and different meanings.

## Keep the intended arithmetic width

An alias can supply a type argument even if every value occupies a
`word`. Check generic calls after a static expression, conversion,
field read or buffer operation. Here `extent` returns the size of `I` in
bytes. Expect 2 and 8. The first call infers `u16` from `k`. Use `<word>`
as in the second call if an older draft relied on 64-bit arithmetic.

<!-- vive:check -->
```vive
type Tag<I> = word
fn extent<I>(x:Tag<I>, n:I):word => sizeof<I>()

pub fn main() -> inferred explicit:word
  static k := word(1) +% Tag<u16>(1)
  return extent(k,0)?, extent<word>(k,0)?
```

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

Use `edit` for storage the caller allows the callee to change. Carry
that permission through forwarding helpers and their calls. Use `val`
for a private copy of a copyable record. Check the lifetime of each
returned view and the finalizer of each transferred owner.

## Keep a draft C interface

Save the old headers and a client that uses them. If a C entry used
separate words for a tag and payload, write a wrapper with those inputs
and outputs and select its [export name](../surface/BUILDING.md).
Compare symbol names, field layout, input modes and failure behavior.
Build and run the client against the new headers and library.

## Rebuild packages and proofs

Set `language = "1"` under `[package]` in each source manifest.
Update dependencies first and rebuild draft `.vpkg` archives from their
sources. Review exports, grants and any minimum compiler version using
the [package guide](../core/design/packages.md#choose-a-language-and-compiler-release).
When refreshing a [public promise](../core/design/packages.md#pin-a-public-promise),
check the input and result types in `frame.logical.slotTypes`. If a slot
names an alias, check its definition in `referencedTypes` too.
From a package directory, run `vive check .`, `vive test .` and
`vive build .`.

Check the procedures you rely on with the
[proof coverage command](../core/design/checked-declarations.md#check-proof-coverage).
Use the [Lean proof tools](../proofs/lean/tools/README.md) to revisit
saved claims against the new checked bodies. A successful build alone
doesn’t establish the same observable behavior or proof coverage.
