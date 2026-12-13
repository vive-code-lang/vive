# Specialize a procedure for an integer type

Use `<T:integer>` when the caller chooses the integer type. Each
occurrence of `T` in one call has the same type. Parameters with a
concrete type keep it. Here the two digits determine `T`. Changing
`first` selects a different digit in the same instance.

<!-- vive:check -->
```vive
pub domain Digit = 0..=9
pub domain Count = 0..=12

fn choose<T:integer>(first:bool, a b:T):T => if first then a else b
fn adjust<T:integer>(value:T, extra:Count):T => value + T(extra)

pub fn run(first:bool, a b:Digit, extra:Count):Digit
  picked := choose(first, a, b)?
  return adjust(picked, extra)?
```

| Call | Outcome |
| --- | --- |
| `run(true, 3, 8, 2)` | Returns 5. |
| `run(false, 3, 8, 2)` | Refuses because 10 is outside `Digit`. |
| `run(true, 3, 8, 12)` | Refuses at `T(extra)` before adding. |

The compiler checks the generic body, then checks its requirements
at the concrete type. Two distinct domains with the same bounds still
have different names and cannot stand for one `T` in the same call.
When the types do not determine `T`, write it explicitly, as in
`choose<Digit>(first, 3, 8)?`.
[Integer parameters](../spec/SPEC.md#s-infer-003) ·
[Fixed parameters](../spec/SPEC.md#s-infer-006) ·
[Predicates](../spec/SPEC.md#s-infer-007)

## Share integer arithmetic in logical functions

If an operation has separate implementations for particular types,
use an interface. Here the loop defines the same checked subtraction
for two types. Both operands and the result have type `Self`.

<!-- vive:check -->
```vive
interface Delta
  fn subtract(left right:Self):Self

static for T in [word i16]
  fn sub_{T}(left right:T):T => left - right
  impl Delta for T
    subtract = sub_{T}

pub fn signed(a b:i16):i16 => Delta.subtract(a, b)?
pub fn unsigned(a b:word):word => Delta.subtract(a, b)?
```

For inputs 8 and 11, `signed` returns −3 and `unsigned` refuses.
[Caller using record fields](../../core/tests/integration/integers/kernels.vive)

## Import an integer procedure

Create two [packages](../../core/design/packages.md), `steps` and
`client`, in adjacent directories. Put one procedure in `steps/lib.vive`.

<!-- vive:check -->
```vive
pub fn step<T:integer>(x:T):T => x + 1
```

In `client/vive.toml`, add the dependency.

```toml
[dependencies]
steps = { path = "../steps" }
```

In `client/lib.vive`, select the public procedure and use a domain
private to the client.

```vive
import steps (step)

domain Count = 0..=9
pub fn run():word => word(step(Count(6))?)
```

From the directory containing both packages, run these commands.

```sh
vive package contract steps
vive package run client --entry run
vive package pack steps -o steps.vpkg --no-summaries
```

The contract lists the requirements in `step.requires`. The run
returns 7. Replace the dependency with
`steps = { artifact = "../steps.vpkg" }` and repeat the run. The
archive includes the required generic body even without optional
optimizer summaries, so the client can still instantiate `step`
without the producer’s sources.

To prevent a library update from silently requiring a wider carrier
or a narrower choice of domains, [pin its public contract](../../core/design/packages.md#pin-a-public-promise).
[Archive rule](../spec/SPEC.md#s-infer-005) ·
[Package checks](../../core/tests/integration/packages/import_contracts.py)
