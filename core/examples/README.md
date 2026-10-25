# Writing a .vive program

From the project root, run `lake exe vive check examples/handoff.vive` or
`lake exe vive run examples/handoff.vive`. The latter interprets the program on
the core machine. For this example, `--allocation-fails` exercises its first
allocation failure. The System interpreter visits the left child first. Both
interpreters choose the first arm of an external `branch` by default and report
if execution exceeds 100,000 steps. Data comparisons always use their operands. Pass `--branch-false` to follow the second external arm.

Leading `import path/to/library.vive` directives resolve relative to the importing file. Each dependency is linked once, and the linked procedures are checked together. See the [word collections](../std/README.md) for a runnable example.

A procedure's `in` list names the ordered slots of its frame. A slot holds a
word, an owner, or starts vacant. A bare input name denotes a vacant local.
The `ok` and `err` lists name live result slots and their types. All other
slots must be vacant at that exit. Use `-` for an empty list, or `=` in a System exit to reuse its input types. For example,
`proc fill in buf:owner index:word result ok result:word err -` names three
slots. A caller must supply the buffer and index. To run a program from the CLI,
define a `main` with vacant inputs that discharges its owners on both exits.

Put each instruction on its own line. Define a jump destination with `label:`.
A line beginning with `#` is a comment. An ordinary primitive continues on
the next line. Use `else label` to send failure there, or `-> yes no` to name
both successors. Both arms of an instruction with two possible outcomes are
checked. Every operation that can produce either outcome in its inferred block
context needs an explicit `else` or `->`. For example, `load value buffer i -> found out_of_bounds` reads a word,
and `lt i limit -> loop done` selects a successor.

| Instruction | Meaning |
| --- | --- |
| `set dst value`, `add/sub/mul dst a b` | Write a word. An operand is a local name or a decimal unsigned 64-bit literal. |
| `and/xor/shl/shr dst a b`, `ctz dst a` | Bitwise words. Shift counts use their low six bits; counting trailing zeroes in zero returns 64. |
| `eq/lt/le a b` | Choose an edge by comparing two words. |
| `alloc dst length`, `release dst` | Acquire or discharge a buffer owner. |
| `grow buf length`, `copy dst d src s n` | Extend an owned buffer with zero words or copy a checked range (overlap allowed). Refusal leaves the owner live. |
| `load dst buf i`, `store buf i value` | Access the indexed word. A bounds failure takes the error edge. |
| `save slot value`, `restore dst slot` | Append a word to a slot's auxiliary stack, or pop one. An empty restore takes the error edge. |
| `views buf program` | Execute a scoped view program against the actual buffer extent. |
| `move src dst`, `clear slot`, `cleanup` | Transfer a slot, clear a word, or clean up a whole frame. |
| `jump label`, `branch yes no`, `return ok/err` | Transfer control. An external branch may take either edge. |
| `call f with a b -> ok err`, `tail f` | Pass the named frame prefix to a callee and retain the rest, or pass the entire frame in a tail call. |
| `dispatch tag in f g with a b -> ok err` | Indirect call. Tags 0 and 1 select the listed functions. An unknown tag takes the failure edge or an optional third destination that retains the argument frame. |
| `taildispatch tag in f g -> invalid` | Tail-call the selected procedure, or jump to the invalid-tag block. |
| `fork f g with a b -> ok err` | Send the named prefix to the left child and the remaining slots to the right. Join both before continuing. Success requires both children to return success. |

The procedure signature is the only place that declares slot types. The checker
infers the context at each label. [handoff.vive](handoff.vive) exercises cleanup on
success and allocation failure. [double-release.vive](double-release.vive) attempts
to release an owner a child has already discharged.


A procedure can place `cold` after its name to keep infrequent work out of its callers’ native instruction stream. It does not affect checking or interpretation.

`call f else failed` infers the prefix length from `f`’s declaration; the same checker verifies the split and both return contexts.

## Programs to run

- [split-view.vive](split-view.vive) grants two children disjoint writable subranges
  of a buffer. A `fork` child declares its access mode, start and length. Reads
  and writes inside the child use offsets relative to its view. The checker
  rejects incompatible literal subranges, including overlapping writers. A
  structurally valid program can still take its error edge if the actual buffer
  is too short.
- [dispatch.vive](dispatch.vive) passes a buffer to one of two compatible writers.
  The tag and result slot remain in the caller's frame. `--branch-false` selects
  the second writer. [dispatch-miss.vive](dispatch-miss.vive) takes a separate
  invalid-tag edge. The caller still owns the buffer there. Either exit from a
  selected callee has already consumed it.
- [chain.vive](chain.vive) follows links stored in an owned array, updates nodes and
  returns a digest and visit count.
- [unhandled-bounds.vive](unhandled-bounds.vive) tries to ignore an out-of-bounds
  store. The frontend requires an explicit failure edge.
- [owner-result.vive](owner-result.vive) passes `check` as a library. Run
  `check-exe` to see the diagnostic for returning a live owner from `main`.

## A bounded channel

[relay.vive](relay.vive) selects the channel package with the first non-comment
line `language channel`. Run it with `lake exe vive run examples/relay.vive`.
The host starts one empty, capacity-one FIFO and supplies its send and receive
permissions to `main`. Signature and cut markers `@tx` and `@rx` identify
those permissions independently of the word and owner slots. A fork can send
the transmitter to one child and the receiver to its sibling. The interpreter
alternates siblings. Both exit signatures of an executable must discharge all
heap owners and both channel permissions. [relay-overwrite.vive](relay-overwrite.vive)
attempts to receive a word into a slot holding a buffer owner and is rejected.

## A service with memory, channels, publication and settlement

[service.vive](service.vive) uses `language standard`. Its entry receives both FIFO endpoints, a publication handle and a fresh transaction. A fork can keep an entire handle with one child or split it according to that library's rules. The publication's writer and reader share the same cell history. Transaction states distinguish fresh, uncertain, committed, abandoned and settled operations.

```sh
lake exe vive check-exe examples/service.vive
lake exe vive run examples/service.vive --lost-ack
lake exe vive run examples/service.vive --cancel
lake exe vive check examples/service-retry.vive
```

The first run reconciles an applied transaction whose acknowledgment was lost. It returns the received word 713, the published value 29, a buffer release and one finish receipt. The second polls cancellation before submission and returns one abort receipt. [service-retry.vive](service-retry.vive) changes the recovery operation to a fresh submission. The checker rejects it while the original attempt is still uncertain.

The CLI chooses a representative schedule and a fixed publication ticket. The executable theorem quantifies over every finite schedule and permitted external outcome. This package runs on the common interpreter. The ordinary native emitter accepts the System source package. [Executable guarantee](../Vive/StandardFrontend.lean)
