# Writing a .vive program

Run Core examples from the `core/` directory. The examples cover different compiler and adapter boundaries; their linked qualification reports retain their original revisions.

[host_owned/](host_owned/README.md) demonstrates the experimental owning-Rust
entry with an ordinary Deque and independent Pair. Its guide uses the opt-in
`nativeOwn` build target and maintained renderer/provider contract.

[owned-records.vive](owned-records.vive) demonstrates the typed storage subset: it transfers a record with an owned payload into and out of a generic vector. See the [stdlib guide](../std/owned-vector.md) for its signatures, compiler support, and proof scope.

[owned-collections.vive](owned-collections.vive) edits an owned packet in a deque, stores it in a hash map, and retrieves it without copying its payload. From `core/`, `lake exe vive run examples/owned-collections.vive` returns `42`. The [collection guide](../std/owned-collections.md) describes the move and lookup APIs.

From `core/`, run `lake exe vive check examples/handoff.vive` or
`lake exe vive run examples/handoff.vive`. The latter interprets the program on
the core machine. For this example, `--allocation-fails` exercises its first
allocation failure. The interpreter alternates between unfinished siblings, takes the first arm of an external `branch` by default, and reports when execution exceeds 100,000 steps. Pass `--branch-false` to choose the second arm. Word comparisons use their operands.

A Surface frontend can emit Core source and run `lake exe vive check-exe FILE` or `lake exe nativeC FILE`. Lean clients call `Vive.Compiler.check` with parsed modules or `Vive.Compiler.fromSource` with one source string. File loading and both in-memory entries produce the same checked graph. [Compiler entry points](../Vive/Compiler/Load.lean)

Use `import channel`, `import publication`, or `import transaction` at the top of a file to use that library’s names. Relative `.vive` imports bring in ordinary procedures. Each file is loaded once and resolves builtin names under its own imports. The linked procedures share a single name table. [Word collections](../std/README.md)

A procedure's `in` list names the ordered slots of its frame. A slot holds a
word, an owner, or starts vacant. A bare input name denotes a vacant local.
The `ok` and `err` lists name live result slots and their types. All other
slots must be vacant at that exit. Use `-` for an empty list, or `=` to reuse all input slot types and capabilities on that exit. For example,
`proc fill in buf:owner index:word result ok result:word err -` names three
slots. A caller must supply the buffer and index. To run a program from the CLI,
define a `main` with vacant word/buffer slots. Its entry may also request fresh library capabilities. Both exits must release all heap owners and discharge the requested library obligations.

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
| `move src dst`, `clear slot`, `cleanup` | Transfer a slot, clear a word, or release the frame’s word and owner bindings and saved words. |
| `jump label`, `branch yes no`, `return ok/err` | Transfer control. An external branch may take either edge. |
| `call f with a b -> ok err`, `tail f` | Bind the listed caller locations in callee order. A tail call forwards the callee’s outcome. |
| `dispatch tag in f g with a b -> ok err` | Indirect call. Tags 0 and 1 select the listed functions. An unknown tag takes the failure edge or an optional third destination that retains the argument frame. |
| `taildispatch tag in f g -> invalid` | Tail-call the selected procedure, or jump to the invalid-tag block. |
| `fork f g with a b -> ok err` | Bind the listed slots to the left child and the remaining formals to the right. Join both before continuing. Success requires both children to return success. |

The procedure signature is the only place that declares slot types. The checker
infers the context at each label. [handoff.vive](handoff.vive) exercises cleanup on
success and allocation failure. [double-release.vive](double-release.vive) attempts
to release an owner a child has already discharged.

A procedure can place `cold` after its name to keep infrequent work out of its callers’ native instruction stream. It does not affect checking or interpretation.

`call f else failed` binds the first caller formals and supplies the capabilities declared by `f`. Other slots and capabilities stay in the caller’s frame. A word-only helper needs no knowledge of a transaction or channel held by its caller.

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

## Resource libraries

| Import | Entry grant | Examples of operations | Obligation on either exit from main |
| --- | --- | --- | --- |
| `channel` | `@tx`, `@rx`, or both | `channel.send`, `channel.recv`, `channel.try-send`, `channel.try-recv`, `channel.close-tx`, `channel.close-rx` | Close each granted end. An omitted end starts closed. |
| `publication` | `@pub:root` | `publication.publish N`, `publication.acquire`, `publication.read` | Return `@pub:observed`. A writer and a reader can split the root. |
| `transaction` | `@txn:fresh` | `transaction.submit`, `transaction.reconcile`, `transaction.poll-cancel`, `transaction.abandon`, `transaction.finish-applied`, `transaction.finish-unapplied` | Return `@txn:settled` with one receipt. An uncertain submission must be reconciled. |

The host supplies only the capabilities declared by `main`. A fork can give `@tx` to the left child and leave `@rx` with the right, pass an entire publication or transaction with a `left` or `right` cut, or use `@pub:split` for the writer and reader. The checker verifies each child’s entry and both outcomes. [FIFO relay](relay.vive) · [Rejected receive into a live buffer](relay-overwrite.vive) · [Vector, FIFO and transaction together](../bench/native/vector-channel.vive)

[service.vive](service.vive) imports all three libraries. Its sender publishes a cell and sends the word 713. Its receiver puts that word in an owned buffer, releases the buffer and submits a transaction. The interpreter and an observation-enabled native build report the received word, publication value 29, heap release and settlement receipt. Cancellation before submission returns an abort receipt. Losing the acknowledgment after submission reconciles to one finish receipt.

```sh
lake exe vive check-exe examples/service.vive
lake exe vive run examples/service.vive --lost-ack
lake exe nativeC examples/service.vive > /tmp/vive-service.c
clang -O2 -std=c11 -pthread -DVIVE_OBSERVE=1 -Iruntime /tmp/vive-service.c runtime/runtime.c -o /tmp/vive-service
/tmp/vive-service --lost-ack
```

The [rejection example](service-retry.vive) tries to resubmit an uncertain transaction. The [executable theorem](../Vive/Model/Scheduler.lean) covers every finite schedule of the checked machine. The [native backend](../bench/native/README.md) gives the standalone executable a bounded word FIFO, a single-writer publication and an in-process transaction adapter.
