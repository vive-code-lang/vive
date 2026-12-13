# Where a procedure gets its types

Read the input names in the declaring file. In
`fn subtract(left right:i32):i32 => left - right`, one annotation
covers both inputs. A shared signature, an interface contract or a
`places` declaration can supply types as well. An argument at a call
site cannot fill a gap in an ordinary input declaration. This lets a
reader check recursive calls against the same signature as any other call.

A local initialized with `:=` takes its type from the expression.
To use the same procedure at several integer types, declare a
[type parameter](private-domain-generics.md). See the
[declaration rules](../spec/SPEC.md#s-infer-001) for input groups,
nominal types and private results.

## Trace a recursive call

In [this program](../../core/spec/examples/private-recursion.vive),
`places: u8` supplies the type of `n` in both `count` and `next`.
Each helper returns `u8`. Only `main` widens the result to `word`.
After [building the proof reader](../../core/design/checked-declarations.md#check-proof-coverage),
run this from the repository root.

```sh
./vive coverage core/spec/examples/private-recursion.vive main
```

Open `exports[0]`. Its `bodies` include all three procedures.
The following entries in `proofs` report `proved` for this program.

| Entry | What it checks |
| --- | --- |
| `sourceContract` | The resolved input and exit contracts agree with the checked Core frame, including which slots are occupied and where loans originate. |
| `sourceFramed` | The reader recovers the operations in the selected lexical bodies, including the recursive calls. |
| `sourceProgram` | The retained definitions and linked Core agree on completed calls, faults, memory and provider state throughout the reachable graph. |
| `sourceEvaluation` | Argument evaluation and effects occur in the specified order. |

Read each entry’s `assumptions`. The contract check takes resolved
signatures as given. The execution results assume lexical expansion,
operand typing, primitive resolution and the same external provider
behavior. Instruction counts and fault locations can differ. These
proofs establish neither termination nor the behavior of arbitrary
native code. For another procedure, `firstUnsupported` identifies where
a particular proof stops. See
[how to read the report](../../core/design/checked-declarations.md#what-does-the-source-mean).

## Which declaration supplied a signature?

Three kernel-checked Lean theorems trace a header through preparation.

1. [`header_iff`](../../proofs/lean/ViveProofs/CoreSyntax/Headers/Logical.lean)
   characterizes a successful read in the scope of the preceding declarations.
2. [`Bound.logical_origin`](../../proofs/lean/ViveProofs/CoreSyntax/Headers/Frame.lean)
   identifies the input row and scope for a stored header.
3. [`header_site`](../../proofs/lean/ViveProofs/CoreSyntax/Headers/Location.lean)
   relates the reported site to the input row. When a family
   expands, the input here is the expanded text.

These results concern the header reader. The procedure report above
checks the resolved contract and the body separately.

The [draft solver and its proofs](https://github.com/vive-code-lang/vive/blob/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/design/inference-proof.md)
document the earlier language that used callers to infer input types.
