# Vive Surface

Surface is Vive’s higher-level source language. Its compiler translates functions and procedures into Core, where the same program can run in the reference interpreter or compile to native code. Start with a function that takes one bounded integer. [Reading Surface code](SYNTAX.md) · [Language reference](spec/SPEC.md)

## Start here

From the repository root, build the compiler with Python 3.11+ and the [pinned Lean toolchain](../core/README.md#try-it).

```sh
./dev build
```

Open the [sum program](spec/examples/sum.vive). Its public function `sum_to(n: Count): Total` adds the integers from 1 through `n`. The input domain `Count` is 0 through 20, and the result domain `Total` is 0 through 210. Both ranges include their endpoints.

<!-- vive:run -->
```sh
./vive check surface/spec/examples/sum.vive
./vive api surface/spec/examples/sum.vive --entry sum_to
```

`check` lowers the module and reports one checked Core procedure. `api` shows the function’s frame and the integer domains reachable through it. Look for `Count` and `Total` under `domains`. To evaluate the function, supply its arguments in declaration order.

<!-- vive:run -->
```sh
./vive run surface/spec/examples/sum.vive --entry sum_to --inputs 20
```

```json
{"status":"ok","result":210}
```

Try `10` to get 55. With `21`, the command rejects the input before running the function. The diagnostic names `Count`, gives its bounds and reports `S_INPUT` with exit status 2. To change the calculation in your own file, follow [Your first program](../docs/first-program.md). For a native executable or a C function that accepts a new count on every call, continue with [Build and export](BUILDING.md).

## Find how to call a procedure

In a logical function’s API, `frame` shows input access and slot
occupancy on both exits. If the function takes an input, `logical`
identifies the transfer and the ordered results. It also reports any
integer defaults.

Use `signature` in the file where you are writing the call. It reports the declaration, inputs, values available on each exit and suggested call syntax. The examples in `calls` quote keywords and hyphenated names, including argument labels such as `` price(`unit-cost`: cost)? ``. Inputs and results in the signature keep their names without backticks. Omit `--entry` to list the visible names.

```sh
./vive signature core/tests/integration/source_forms/logical_calls.vive --entry pair
```

In [this example](../core/tests/integration/source_forms/logical_calls.vive), `low, high := pair(x)?` binds the results in their declared order. The explicit form `invoke pair(low, x, high) else refused` passes the places in frame order and branches to `refused` on failure. See [querying a file or package](BUILDING.md#inspect-a-call) for imports and generic procedures.

To read the checked body and its callees in a checkout, use
[`./vive context FILE --entry NAME --dependencies`](EDITING.md#selected-function-context).

## Choose a guide

| Task | Start with |
| --- | --- |
| Read or write a function | [Syntax guide](SYNTAX.md), [source rules and supported profiles](spec/SPEC.md) or [HTML reference](spec/SPEC.html) |
| Build a project | [Package guide](../core/design/packages.md), [small programs](../examples/benchmarks-game/README.md) or [durable key-value server](../examples/durable-kv/README.md) |
| Find a library operation | [Standard library](../core/std/README.md) |
| Export native code | [Build and export](BUILDING.md), [lowering to Core](CORE_INTERFACE.md), [call sharing](CALL_SHARING.md) and [supported targets](../docs/spec/CPU.md) |
| Change an existing definition | [Checked edits](EDITING.md), [editor setup](../editors/vive/README.md) and [native debugging](../core/design/debugging.md) |
| Check a change | [Test selection](TESTING.md), [feature coverage](FEATURES.md) and [resource protocols](RESOURCES.md) |
| Contribute to Surface | [Contributor workflow](AGENTS.md), [current work](STATE.md) and [roadmap](PLAN.md) |
| Review a design or measurement | [Decisions](DECISIONS.md), [research](RESEARCH.md) and [token studies](TOKENS.md) |

[All Vive documentation](../docs/README.md)
