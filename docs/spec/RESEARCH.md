# How the Vive references are written

This note records the outside references that informed the organization of the paired specifications. For the current editing procedure, follow the [maintenance guide](README.md). For a language rule, consult the [Surface](../../surface/spec/SPEC.md) or [Core](../../core/spec/SPEC.md) reference.

## Lessons adopted

| Editorial question | Vive's choice | Source consulted |
| --- | --- | --- |
| How can a reader tell a language rule from a target restriction? | Define grammar notation before using it. Name the edition and the profile in which a rule applies. | [Go language specification](https://go.dev/ref/spec) |
| How can a test continue to refer to a rule after a chapter moves? | Give the rule a stable ID and map executable clients to that ID. Investigate discrepancies between the text and compiler behavior. | [Rust Reference introduction](https://doc.rust-lang.org/reference/introduction.html) |
| How do we keep the printed grammar current? | Include the canonical EBNF in the generated Surface edition. Use an independent grammar probe on the examples. | [Rust Reference grammar maintenance](https://rust-lang.github.io/reference/dev-guide/grammar.html) |
| Which phase does a requirement govern? | Identify what Surface parses and elaborates, what Core admits, and what the interpreter or native host observes. | [WebAssembly semantic phases](https://webassembly.github.io/spec/core/intro/overview.html#semantic-phases) |
| Where does a first program belong? | Use the layer guide for a walkthrough and the reference for precise lookup. Link the example to its rule. | [Swift language guide and reference](https://www.swift.org/documentation/tspl/) |

## Applying these lessons

A useful rule names an operation, states its preconditions and describes the outcome that a caller can observe. For a borrowed result, identify the parent and how long it must stay live. Give the reader a direct path to the corresponding rule in the other layer. [Surface VC-005](../../surface/spec/SPEC.md#vc-005) · [Core VC-005](../../core/spec/SPEC.md#vc-005)

## Visual decisions

The reader has a chapter list, searchable rule IDs and direct links to the companion edition. Wide code and tables scroll within a chapter. Local fonts and assets support reading from disk, and ordinary links work with JavaScript disabled. The pipeline animation illustrates the phases and has a static alternative. See the [reader checks](README.md#check-the-browser-readers) and [design guide](../design/DESIGN.md).
