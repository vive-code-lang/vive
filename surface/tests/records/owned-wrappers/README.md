# Moving a vector through records and results

The [examples](owners.vive) move a vector and a snapshot of scalar
metadata through a record, an `Ok` payload, and several calls.
`using on fail` disposes of the value held at that step if a checked
conversion or later argument refuses. When the selected arm moves the
owner into a consumer, the consumer handles cleanup.

The entries named `candidate` and `stored` match a fresh or saved result.
`consumers` and `forwarders` transfer the entire result. `metadata` carries
nested records, and `terminal_errors` distinguishes a consuming refusal
from a successful close. To inspect one outcome, run

```sh
./vive run surface/tests/records/owned-wrappers/owners.vive --entry consumers --inputs 3 1 0 0
```

The result is `[0,10]`. Change the third input to 1 for a stored
`Err(0)`, encoded as `[1,0]`. Change the last input to 4 to make the
last argument refuse before the caller transfers the owner.

## Check the examples

After building Vive, run the component tests and the [native replay](../../owned_wrapper_cases.py).
The replay needs the pinned Lake and a C compiler with address and
undefined-behavior sanitizers. Set `CC` to choose the compiler.

```sh
python3 -m unittest surface.tests.component.test_owned_results surface.tests.component.test_owned_products
python3 -m surface.tests.owned_wrapper_cases
```

The thirteen original `CASES.json` files supply 87 input and output rows.
Another six [product rows](../../owned-products/CASES.json) and
[terminal outcomes](../../owned-products/terminal-errors/CASES.json) yield
one score each. `unpack_one` reads the first vector and disposes of the
second. `finish_two` reassembles both owners after reading their metadata.
Each close consumes a vector on either exit and contributes independently
to the score. The component tests change field order or force a close
status to show which observations distinguish these errors.

Reference checks the outputs, refusal, absence of faults, and remaining
elements. C uses both an output-pointer call and a returned struct at O0, O2
and with sanitizers. A refusal leaves the pointer words untouched and the
struct's result fields zero. These are finite checks over the current
examples. The compiler, C runtime and allocator remain trusted.

The component suite also checks nominal identities, copying, reuse after
transfer, leaks, and assignment over live owners. A wildcard can discard
a payload that has an implicit disposer. It cannot discard a resource
requiring an explicit terminal operation.

## Earlier SF-007 one-owner wrapper admission ledger

The rest of this page and the [draft packets](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/records/owned-wrappers)
record the earlier syntax, API restrictions, proposals, and measurements.

Eight NEW literal abstract histories live in `LEDGER.json`. These are manually authored semantic expectations, not Source grammar, a new executable model, Core admission or native evidence. No existing duty/pinning model is recreated or rerun. Reuse the existing [duties control](../../../../tests/value_contracts/duties/README.md) and [pinning control](../../../../tests/value_contracts/pinning/README.md) by reference; their repository paths and original/additive pins are also recorded in the ledger. Their exact-instance, returned-duty and handle/place distinctions remain separate authorities.

Each wrapper contains one exact owner and metadata `{sequence:7,ready:true}`. Transfers change the responsible binding; they neither duplicate the owner nor settle it. Destructive unpack consumes the complete wrapper. Existing ordinary copyable records retain snapshot/default behavior. IDs A/B denote logical resource duties, not allocator pointers or wrapper addresses; reallocating a vector may change its pointer without changing that duty. Equal metadata does not merge duties. However, wrapper type alone does not express which same-type owner an algorithm intends to close. Events are semantic ledger events; only explicitly named adapter actions are proposed external effects.

Constructor transfer spelling and the commit boundary are unresolved. No silent move, implicit destructor or native struct ABI is selected. The terminal contracts are explicit: the retained Err0 operation returns a replacement wrapper to the same owner; an explicitly chosen abort later settles it while preserving primary Err0. The consumed Err0 operation itself settles the duty, so a second terminal is invalid. Both differ from a checked Trap, whose exact retained custody and explicit cleanup are separately listed. Terminal failure, process death and cancellation policies are not invented here.

W07 duplication is a noncopyable-custody refusal. W08 is conditional on a SEPARATELY DECLARED request association, job8->A108, and is not a blanket static wrong-owner rule. Without that protocol, closing another live same-type wrapper can be legal under normal custody/order rules. A wrong choice can instead be an admitted algorithmic routing fault caught by an independent request/event oracle, whose executable Source/Core admission must first be established. F02 distinguishes these two controls and claims neither is currently qualified. Recovery suffixes account for remaining duties; they do not claim a statically refused program runs.

A first actual implementation could use the real vector provider plus an instrumented allocator/drop observer for transfer, staging, trap and exact cleanup. A Core resource boundary may be needed to block whole-wrapper memory drop; that refusal is separate from establishing the Source child-terminal policy. Additional declared adapter contracts are required to qualify both retained and consumed Err0 operations. Nothing assumes inline opaque SSH/host-owned fields work: that Core native profile remains blocked. Files, locks, transactions, buffers and SSH still require their own terminal/dependency policies. No loans, public facts, async/cancellation, broad native boundary or performance claim follows.

Review correction: W08/F02 now distinguish declared instance coupling from ordinary same-type admission and an algorithmic wrong-route fault. The first implementation must select any coupled contract separately. No Source static exact-instance promise follows from these abstract labels.
