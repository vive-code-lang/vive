# Core type-system design

The public type of an operation should tell a caller what value comes back, which data it may access, and who must act after each outcome. The implementation should be free to lay out ordinary values inline and erase every distinction that the running program cannot observe. The design has to earn memory and resource safety, an economical way to express systems programs, and native performance with small binaries.

## What the checker has to know

We propose one source-level judgment. The executable fragments below test parts of it and several compositions.

```text
value types, live owners, available loans ⊢ expression
    ⇒ for each exit, a result type and the owners and loans still in scope
```

A value type determines its representation and what its fields can contain. An owner records the duty to perform a protocol action or pass that duty to another owner. A loan gives temporary access to particular storage. On return, responsibilities can reside inside the result, including an error result. At a call boundary, anything outside the callee's declared access and obligations stays with the caller. A library can hide an arbitrary representation behind that boundary if it can prove its operations implement the public protocol.

For separate instances of an arena or reactor, a handle also needs to name its issuing instance. The application should get this relationship from the creation call. A small generation number alone identifies a slot only within its own table. The reactor and publication proofs below each model a single instance.

## Values and permissions

Start with machine scalars, products, sums, generic parameters and functions. An ordinary word and a resource handle can have the same bits. The right to copy, discard or transfer the handle belongs to its type. For a product, the live fields carry their owners together. For a sum, only the selected arm owns anything. A generic body that accepts an unknown type owes the same guarantees for a scalar, an aggregate containing a file, and an aggregate containing several different cleanup obligations.

An owned value can move. Duplication requires permission to copy. Discarding a value requires a disposition for everything it owns. Destructuring a result and forwarding its error must preserve owners on the error arm. A separately checked generic transformation preserves the multiplicity, identity and policy of every owner for every interpretation of its opaque type parameters. The same erased operation tree can still require different machine instructions for different layouts. [Value calculus](Colang/Types.lean)

Ownership and access are separate judgments. A temporary grant has a root, a footprint and an access mode. Reading can share an immutable footprint. Editing requires exclusive authority over the footprint. A reborrow may narrow that footprint or downgrade access. Forking checks the grants given to the children and suspends the parent's conflicting grant until join. A range checked once can authorize disjoint writes without checks for ownership on each word. Scalar bounds checks remain a valid implementation when static evidence runs out. [Fork, join and address model](Colang/Memory.lean)

Caller-visible borrows should normally be lexical or tied to a named input. Values that escape carry the regions they can reach, including through closures. An experiment with an entire record capture rejected a closure returning a scalar from an independent field. Extracting the fields used by the closure admits that program, and a Lean theorem relates calls of the transformed closure to the original on any later heap. Arbitrary higher-order function inference is a further design problem. [Capture study](Colang/Capture.lean)

## Responsibility and control flow

A live resource has a responsible owner. A move changes the owner. A terminal action consumes the responsibility. Every exit through normal return, failure or cancellation must account for it. A file can have automatic disposal. A writer may require an explicit successful finish and an abort path. Acquisition and handoff must establish responsibility atomically with respect to the modeled cancellation points. Real adapters must implement that atomicity. For operations that can outlive their caller, a pending cleanup job is itself an owner.

For example, consider the following proposed public signature.

```text
submit(take request) -> Applied(Receipt) | Refused(Request) | Unknown(Pending)
```

On refusal the caller can try somewhere else because it gets the request back. On a lost acknowledgement it owns a different value. The library can give `Pending` a reconciliation operation if the remote system supports one. Otherwise the caller has to propagate the uncertain outcome. Ordinary callers pattern-match a result. The library author supplies the difficult proof about what the remote system guarantees.

A library supplies the meaning of its operations. It describes abstract states, the possible outcomes of each operation, and which outcomes may be returned to its caller. It can prove a representation invariant once against its own raw machine. The caller checks the published states and outcomes. The [interface calculus](Colang/Interface.lean) proves this rule for arbitrary library states and finite Boolean-result programs. Its settlement example has a raw machine that can apply an operation twice after a lost acknowledgment. The checked caller can report a definitive result only because the modeled adapter offers a definitive reconciliation operation. A separate counterexample proves that a caller observing only the timeout cannot choose a retry that is correct in both worlds. [Recovery counterexample](Colang/Counterexamples.lean)

The resource checker follows branches and maintains a set of possible ownership contexts at a join. It merges whole contexts that agree, preserving correlations between slots and exit causes. This gives the same acceptance decision as the executable path-by-path specification. On sixteen diamonds with equal poststates the reference checker invokes its normal continuation 65,536 times. The merged checker invokes it once. Distinct poststates can still grow exponentially. [Ownership and exit semantics](Colang/Resource.lean) · [Equivalence and growth experiment](Colang/Flow.lean)

At runtime, a join can erase ownership state when all predecessors agree. If the same shared continuation must close a live handle on one incoming path and leave an already closed handle alone on the other, it needs distinguishing information. That can be control flow or a bit. This is a semantic cost we can identify before deciding how to lower the program. [Cleanup lowering](Colang/Cleanup.lean)

A loop has to reestablish its entry conditions on every backedge. The control-flow checker lets a loop mutate a live array arbitrarily often before finishing the owner on exit. A nearby program finishes the array and jumps back to read it. The raw execution succeeds on the first visit and faults on the second. For every accepted graph the proof covers all finite execution prefixes and accounts for all issued resources on each observed return. A diverging path can keep owning a resource. Eventual release needs a separate progress argument. [Cyclic control flow](Colang/Control.lean)

The executable inference pass starts with an entry label and the function's arguments. It discovers the reachable blocks, checks their inputs and issues a checkable certificate. A loop's runtime trip count contributes nothing to this analysis. Requiring identical capacities on both incoming edges can reject a program that swaps two differently sized buffers before closing them both. [Inference and counterexample](Colang/Infer.lean)

## Concurrency and resource identity

The right to access storage, the duty to dispose of a handle, and the identity of an in-flight operation are three different facts. Two Unix file descriptors can have independent close obligations while sharing a file offset. Two memory mappings can expose the same mutable backing through different virtual addresses. An allocator that supplies fresh word arrays can justify exclusive backing. A library wrapping shared mappings needs a different contract.

A checked transfer moves custody from sender to queue to receiver, or into cleanup. The scheduler may interleave cancellation with any modeled instruction. Every reachable state must have exactly one holder or receipt per issued obligation. Joining also requires the workers to have terminated. All receipts can be present while a second receiver is still blocked. The transfer proof handles automatic disposal. Extending it to mandatory protocol outcomes requires preserving which terminal action occurred. A queued callback can carry both a borrowed read and an owned sum. When the queue cancels it, cleanup follows the active variant. When the worker runs it, the callback can read the borrowed data once before releasing its owners. [Concurrent custody](Colang/Concurrent.lean) · [Source-to-task transfer and join](Colang/Transfer.lean) · [Callback and receipts](Colang/Callback.lean)

Communication has a separate progress contract. A compositional rule checks finite endpoints against dual session types. Two peers that both send before receiving can drain both queues, yet strict duality rejects them. A second checker accepts exactly the safe, progressing closed pairs under the modeled finite FIFO semantics. Both admission paths justify erasing wire type tags for that closed pair, including when payload values determine subsequent branches. Exhaustive scheduling has exponential worst-case work. Across a network, independent well-typed pairs can form a wait cycle. [Endpoint checks and erasure](Colang/Protocol.lean) · [Wait dependencies and an exact finite oracle](Colang/Counterexamples.lean)

In a completion-based I/O reactor, a cancellation acknowledgement can arrive before the device has finished writing. It can also arrive after the buffer is available for another request. We track an operation tag and a write grant separately. The target completion ends the write grant. The slot that owns the tag stays reserved until its remaining acknowledgement arrives. The checked reactor admits disjoint slices of one buffer and rejects two outstanding operations that could write the same byte. The proofs assume synchronized admission, accurate backing identity and correctly attributed device events. [Completion routing](Colang/Reactor.lean) · [DMA grants](Colang/DeviceGrants.lean)

Shared mutable memory also needs an ordering rule. A publisher writes a payload, then makes a generation visible with a release store. A reader gets a read-only loan after an acquire load observes that generation. Reusing one ready bit for successive publications admits a schedule where the reader sees the older release while trying to read the newer payload. The safe interface refuses generation reuse on exhaustion. The proof covers a single producer, one flag and stable write-once payloads. [Publication model](Colang/Publish.lean) · [C++ atomic ordering](https://eel.is/c++draft/atomics.order#2)

## Implications for generated code

A source call names owner slots and subranges. It cannot manufacture allocation identities. For exclusive initialized word arrays, the ownership conservation theorem supplies distinct backing roots, and the checker derives both the live bounds and the aliasing premise for lowering. The native loop proof establishes that destructive stores compute the specified result from the input snapshot and preserve other addresses. An overlapping forward copy gives a different answer on the raw machine. Typed placement adds the finite address-space and cell-width premises needed to reason about distinct physical bytes. Pointer provenance and foreign access still belong to the allocator and ABI contract. [Checked calls](Colang/Call.lean) · [Client composition](Colang/Client.lean) · [Native loops](Colang/Kernel.lean)

The batch indexer follows the same job from a frame grammar through a queued invocation, a mutable array of offsets, and the IR used by its C emitter. On each outcome the array contains exactly the accepted prefix and preserves every following word. The scheduler permits cancellation before invocation. If the queue still owns the job, closing it preserves the entire output on every later schedule. Once a worker has received the job, closing the queue leaves the worker free to run it. An invocation is one scheduler step. The native pilot links the emitted loop to a host that reads a batch, splits the work across threads, and writes the resulting index. [Source and lowering](Colang/Pipeline.lean) · [Scheduled job](Colang/IndexJob.lean) · [Byte access](Colang/IndexGrants.lean) · [Native results](bench/pipeline/RESULTS.md)

Generic machine-code identity depends on the observations a program can make. A slice-length query can share one body across 32 nominal types. A byte-length query with the same callback ABI depends on the element width. In the size experiment, all 32 registry entries remain reachable even when they share a body. Their pointers and relocations still occupy space. The proposed source semantics let a generic callable share code when results and effects agree. An FFI that promises distinct callback addresses would need separate entry points. [Shape proof](Colang/Shape.lean) · [Size measurements](bench/RESULTS.md)

## What the experiments decide

| Question | Decision supported by the workbench |
| --- | --- |
| How much resource state must survive compilation? | Erase agreed facts. Carry a discriminator across a genuinely mixed cleanup join or preserve the distinction in control flow. |
| Can zero-copy code use local borrow rules? | Checked field projections, scoped disjoint slices and a bounds-checked frame scanner work. Heap-stored arbitrary closures and returning multiple loans from recursive functions need broader composition. |
| Can storage protocols be implemented behind an interface? | A library-owned initialized prefix and a tagged transfer point account for every handle during partial construction and interrupted cleanup. The interface theorem permits a different internal invariant per library. [Partial construction](Colang/Builder.lean) |
| Can indefinitely retained keys stay small? | A finite key space cannot guarantee endless reuse and permanent stale-key rejection together. Retire a generation-exhausted slot, or require a lifetime boundary that limits retention. [Arena proofs](Colang/Arena.lean) |
| Do safe native loops require large or slow binaries? | The frame scanner, long arithmetic loops and real-descriptor cleanup probes give compact native code. A short arithmetic loop can still be materially slower than Rust. A larger vector epilogue buys speed at some lengths and loses it at others. Keep this a backend decision. [Native measurements](bench/RESULTS.md) · [Scanner](bench/scanner/RESULTS.md) · [Cleanup](bench/cleanup/RESULTS.md) |

## Confidence boundary

The Lean theorems quantify over the programs, states and schedules of their named calculi. The connections include generic payloads inside a cancellation-aware callback, native loop calls inside cyclic resource-managing code, byte grants inside a completion reactor, and an indexed output buffer inside a scheduled job. A proof about one machine transfers to another through a stated relation. The C renderers, optimizing compilers, OS, allocator and foreign implementations are outside these proofs. Benchmarks measure their behavior on one x86-64 host.

The native indexer answers one throughput and binary-size question for a borrowed input and caller-owned output. Its OS and thread code is handwritten. The next design test is to express that host in a small common source language, including a fallible allocation, task startup failure and shutdown while a request still owns a buffer. A successful design must let a reader see who owns the buffer at each exit, permit the ordinary code to type-check with local annotations, and keep the checked representation competitive on the same native program. General recursive data, weak-memory synchronization, multiparty progress under backpressure, FFI layout and practical inference still need broader coverage.

## Research precedents

Linear Haskell attaches usage information to function arrows. Cogent relates pure values to destructive updates, and reachability types track which aliases can cross abstraction boundaries. Actris combines asynchronous message protocols and shared-memory reasoning. These are competing tools for explaining a guarantee. Our criterion is the program a rule admits, the failure it excludes, and what remains in the emitted code. [Linear Haskell](https://arxiv.org/abs/1710.09756) · [Cogent](https://www.pure.ed.ac.uk/ws/portalfiles/portal/237868824/Cogent_O_CONNOR_DOA01092021_VOR_CC_BY.pdf) · [Reachability types](https://www.cs.purdue.edu/homes/aref/CGR/oopsla2021-pdfa.pdf) · [Actris](https://arxiv.org/abs/2010.15030)
