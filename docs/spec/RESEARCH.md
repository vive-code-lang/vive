# How the Vive references are written

This note records the primary references used to design and maintain the paired specifications. The organizational choices below are Vive's editorial decisions; they are not claims that those projects use Vive's maintenance machinery.

## Lessons adopted

| Reference | Observed practice | Vive application |
| --- | --- | --- |
| [Go language specification](https://go.dev/ref/spec) | Defines its grammar notation, lexical structure, types and operations in one navigable reference; annotates language-version changes and implementation restrictions | Define notation before grammar, give observable rules, name editions and separate implementation limits |
| [Rust Reference introduction](https://doc.rust-lang.org/reference/introduction.html) | Separates the reference from tutorials/library/tool manuals; provides rule identifiers, rule/test links and edition notes; treats compiler/text disagreement as a defect to investigate | Stable local rule IDs, conformance links and explicit status; keep research plans and narrative outside the language rules |
| [Rust Reference grammar maintenance](https://rust-lang.github.io/reference/dev-guide/grammar.html) | Keeps grammar in structured Markdown blocks and derives rendered grammar/linking from that source | Maintain one canonical EBNF file and generated inclusion; validate grammar references and candidate source examples |
| [WebAssembly semantic phases](https://webassembly.github.io/spec/core/intro/overview.html#semantic-phases) | Organizes the specification around decoding, validation and execution | Separate Surface parsing/elaboration, Core admission, modeled execution and native/host boundaries |
| [Swift language reference](https://www.swift.org/documentation/tspl/) | Presents a language reference alongside a tour and language guide | Make the spec usable for precise lookup without turning it into the implementation plan |

The maintained Rust Reference states its own limitations, including ongoing work on rule/test coverage and rule-ID organization. Vive adopts the useful idea of explicit rule/test traceability; it does not claim that an external reference supplies a finished normative standard for Vive. [Rust Reference](https://doc.rust-lang.org/reference/introduction.html).

## What makes a rule useful

A rule should answer what source is allowed, what information checking requires, what happens when it runs, which outcomes retain responsibility and which implementations actually support it. Grammar alone cannot define aliasing, overflow, cancellation or foreign behavior. Equally, a list of ambitions cannot replace a grammar that can be applied to complete examples.

The Surface edition therefore selects a concrete **candidate** source form for review. It keeps the existing familiar/compact/structured authoring experiment open. Keyword-free declarations and `:=` bindings remove repeated introductory words and distinguish binding from update, but no token or agent-success win is claimed without the held-out study.

Core's reference follows the source of the published implementation. Different rule tables and checkers are named as different profiles; model-only capabilities remain separate. Required Surface information is mapped to an actual admissible entry or recorded as a pending connector.

## Maintenance decisions

The two Markdown documents are authored references. A shared JSON manifest produces the same compatibility table in each; it also maps retained features and conformance cases. An interface hash lock catches unreviewed source drift. Both generated HTML editions are checked for reproducibility rather than edited separately.

These are complementary controls. A current hash is not a proof; matching documents are not a translator; a passing fixture is not universal program correctness. The report keeps editorial parity, selected Core execution, pending Surface lowering and formal/native boundaries distinct.

The preservation ledger and original research remain sources for rationale and acceptance. This spec project does not discard achieved Core models, the SSH example or broader resource families to make a smaller-looking document.

## Visual decisions

The owner's `makeover` skill and frontend-design/type/motion guidance informed the reader. The existing approved identity supplies the theme. Technical diagrams are authored vector graphics; the small animated pipeline is an illustrative GIF. Neither is a recording of an implemented Surface compiler.

The design favors a persistent chapter rail, a comfortable text measure, large chapter headings, compact rule references and independently scrollable code/tables. It provides explicit light/dark controls, local fonts, ordinary links, no-JavaScript reading, a static reduced-motion alternative and print styling. These choices support the reference's lookup and long-reading use cases.
