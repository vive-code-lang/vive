# Generated control flow has a compiler budget

The original count-iteration trial emitted a deeply nested Rust body for a 222-slot Core program. On Linux x86-64, rustc 1.87.0 exhausted its parser stack with the default settings. A 16 MiB compiler stack let the same Rust source compile. The [follow-up](../../benchmarks/results/2026-11-06-core-followups/README.md#rust-default-stack-compilation-on-linux) also tested Rust 1.99.1 and the C-backed Rust interface. With the body compiled in C, the maximum delimiter depth in the generated Rust fell from 1,080 to 4. Both Rust versions passed all 480 archived native observations with the default stack.

For current exports, use the [native worker guide](../../core/tools/native.md). The original failure and proposed remedies below show how a program can pass source admission and exceed a limit in the downstream compiler.

## Observed boundary

At Source `d7177af7f` with actual Core tools built at `179578946`, the first
inline scalar export has 222 generated word slots. Core admission, declaration
inspection and forty compiled Reference observations pass. Rust export succeeds,
but the first O0 `rustc` process terminates with SIGSEGV and reports a parser
stack overflow. No native observation completes. The
[exact failed receipt](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/docs/research/results/surface-count-iteration/first-native-build-failure.json.gz)
preserves the generated Core/Rust, observer, command, tool version and streams.
The attempted binary is absent after checked failure cleanup.

The actual tool is rustc 1.87.0, commit
`17067e9ac6d7ecb70e50f92c1944e545188d2359`, LLVM 20.1.1, targeting
`x86_64-unknown-linux-gnu`. Its diagnostic suggests
`RUST_MIN_STACK=16777216`. An [explicit development replay](results/surface-count-iteration/stack-envelope-probe.json) of the same retained
Rust input with that setting compiles and returns the first frozen empty-sum
answer. The binary is retired, recovering 3,743,744 allocated bytes. That one
probe does not qualify the remaining cohort or default-stack compilation.

Rust's [source at the observed compiler revision](https://github.com/rust-lang/rust/blob/17067e9ac6d7ecb70e50f92c1944e545188d2359/compiler/rustc_interface/src/util.rs)
uses this environment setting in its compiler-thread stack configuration.
The [official environment-variable reference](https://doc.rust-lang.org/stable/unstable-book/compiler-environment-variables/RUST_MIN_STACK.html)
identifies it as an internal, undocumented interface. Accordingly, the retried
receiver records and fixes the setting equally for every candidate/control
process. It does not add the variable globally or imply a stable public compiler
configuration contract. Functional qualification under that explicit envelope
would still leave the ordinary compilation limit open.

The subsequent [complete count-loop replay](../../surface/tests/count-iteration/README.md)
passes the finite corpus under that explicit setting, including a separate
Source `9c49a7393` / actual Core `0e10d74fa` run. It does not close the
default-stack issue. A [text-only inspection](results/surface-count-iteration/generated-rust-labels.json)
of saved exports makes the layout lead concrete:

| Saved unit | Rust bytes | Labeled blocks | Longest consecutive opening chain |
| --- | ---: | ---: | ---: |
| Count, inline | 52,308 | 1,352 | 1,079 |
| Count, shared | 54,331 | 1,417 | 420 |
| While control, inline | 58,975 | 1,518 | 1,135 |
| While control, shared | 60,167 | 1,583 | 420 |

These counts identify adjacent generated label-opening lines, rather than
measuring compiler AST depth, time or memory. They do not establish that the
shared case compiles with the default stack. Investigate layout that retains
every guard before attempting more involved guard elimination; repeated label
blocks around straight-line instructions need not reflect semantic nesting.

## Direction to evaluate

| Approach | Possible benefit | Obligation and risk |
| --- | --- | --- |
| Reuse checked helper procedures | Shallower emitted bodies and less duplicated source | Keep both inline/shared controls; native compilers may inline again, and extra signatures/calls can cost size or time |
| Flatten structured continuation output | Avoid nesting proportional to CFG length | Preserve success/refusal destinations, cleanup, slot occupancy and value publication; no renderer rewrite without independent controls |
| Bounded dispatcher fallback | Cap syntax depth for difficult graphs | A program-counter loop can add branches and enlarge output; measure before adoption |
| Explicit target depth budget | Fail with an actionable target diagnostic | Do not silently lower Source limits or call an export-only success a compiled program |

Prefer a verified structural rewrite over an always-present runtime mechanism.
Start by separating semantic CFG depth from the depth the renderer introduces.
Compare equal-output C and Rust controls where both targets admit the program;
different host transport capabilities remain separate profiles. No approach is
selected solely because it produces fewer source lines.

## Required next checks

Keep the original failure. Replay all sixty independent histories, both source
forms and both call styles under an explicitly recorded tool envelope before
source counting. Separately add near-budget graphs with loops, repeated guards,
joined ordinary outcomes and returned values. A renderer change also needs
resource/refusal/cleanup controls for any affected owning profile, even if this
first scalar reproducer contains no owners. Do not alter literal answers,
weaken warning checks or drop the failing style to make a comparison pass.

Record compile success, actual tool resources and failures separately from
runtime behavior. Timing, peak memory, binary size and whole-agent cost need
matched measurements; the stack override establishes none of them. Coordinate
Core rendering work with its owners while Surface continues bounded composition
and independent connector tests.
