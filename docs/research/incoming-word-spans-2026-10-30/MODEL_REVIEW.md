# Incoming word span: baseline checker and model review

Manual review of Git source `bb4a59095369dc6db7ec940e81a1f0c1b2ba0499`. All source citations below refer to that revision, with paths relative to `core/Vive`. This baseline pass preceded the frozen candidate; the [later admission review](ADMISSION_REVIEW.md) covers `66f`. No compiler, checker, proof, export, test, native subject or static-check execution occurred.

## Answer

The baseline does not admit an incoming word `span` as an ordinary parallel capture. It admits incoming `bytes`/`mutbytes` through a specific exception, while `span`, typed `slice<T>` and local borrowed views fail the mobility path. This prevents the proposed span-in-worker scenario in this baseline; it is not a reason to label an unfrozen extension faulty.

There are two distinct alias models. The public Reference host-value entry cannot represent physical span/byte aliasing. The separate physical `ByteRanges` loan model can represent it: it converts word spans to byte extents and permits overlap only when both accesses are read-only. Ordinary slot custody and local borrow ancestry do not discover aliasing between separate host arguments. Connecting incoming physical storage to the compatible-loan assumptions is a native-entry/provider obligation; the completed [native review](NATIVE_REVIEW.md) traces that connection separately.

## Classification and lifetime

- `Values/IR/Declarations.lean:75–83`: `isByteView` means exactly bytes or mutbytes. `isHostView` additionally includes span. `isBorrowed` additionally includes ref/slice; these are distinct predicates. `owns`, lines 87–89, says none of those borrowed representations owns storage.
- `Values/Aliases.lean:63–66` makes `span` a builtin atom. Lines 129–136 resolve `slice<T>` to the separate `.slice T` constructor, and lines 138–141 recursively normalize aliases. This module resolves type names; it is not a physical pointer-alias analysis. A renamed span retains its span type classification.
- `Values/IR/Declarations.lean:346–353` accepts live host views in ordinary public host entries, alongside word arguments/results. Typed slices are not included in this host-view whitelist. The public Reference `HostInput` likewise has no typed-slice constructor (`Values/Reference/Host.lean:9–10`).
- `Values/Check/SlotDeclarations.lean:84–85` requires ordinary borrowed parameters to remain live on both exits. `Check/Resolve.lean:190–199` prevents moving borrowed values and dropping ordinary incoming borrowed parameters. `Resolve.lean:224–231` permits span projections and reads; an incoming span cannot be rebound.
- `Values/Check/Flow.lean:48–51` classifies a live incoming slot without a declared `loanFrom` as `.live`, not as a borrow relationship to another input. The checker therefore has no inferred origin edge between an incoming span and an independently supplied mutbytes argument.

Local ancestry is different. `Values/Loans.lean:18–27` records parent retention; `BorrowPath.protects_root`, lines 67–81, proves a live local descendant protects its root. `Values/Check/Effects.lean:68–78` rejects unavailable roots with live loans; lines 207–211 prevent bypassing live mutable-byte scoped positions on a call. These rules protect source-established relationships. They do not compare separate host pointer addresses.

## Ordinary parallel captures and custody

`Values/Parallel.lean:31–51` requires named, whole-argument worker calls, consistent right calls on both left outcomes, and disjoint actual slot indices. In particular, lines 45–47 require `(leftSlots ++ rightSlots).Nodup`. Different slot indices are not proof that their physical backing ranges differ.

`mobileParams`, lines 56–66, admits the enumerated owned/mobile shapes and rejects the other constructors by its final `none` case. This excludes span, ref and typed slice. `node`, lines 138–148, exempts only an original live formal (`i < args.length && a.live`) whose type satisfies `isByteView`. Incoming span does not satisfy that predicate. Local spans or local byte views do not satisfy the incoming-formal condition. The baseline diagnostic is produced through `needs` at lines 92–93: the capture type “is not mobile.” This is a source-derived admission conclusion, not a checker execution result.

`checkWorker`, lines 77–80, consults a transitive restriction set; its diagnostic must not be treated as a guarantee that workers cannot fault at runtime. `Parallel.check:171` obtains that set with `p.callRestrictions instances true`. The Boolean is named `workers`, not `allowFault`:

- `Values/CallEffects.lean:45` adds foreign leaves without `threadSafeForeign` as worker exclusions.
- Lines 49–54 also retain reachable modeled direct fault sites: `Instr.faultArgsWith:9–12` returns `some []` for literal `.fault`, hash, and nontrivial equal/compare operations. Therefore this baseline producer still excludes a worker with a reachable literal internal `.fault`; `workers=true` is not an internal-Fault permission switch.
- For worker analysis, lines 56–58 collect all call edges; lines 59–67 propagate exclusions, including concrete specialization edges. `CallRestrictions.contains:22–23` selects the concrete instance result when present.
- `Values/Instantiation.lean:27–31` skips foreign and method declarations when scanning their bodies. Their trusted/native behavior is not analyzed by that scan. The restriction set therefore does not establish that every possible native/provider worker exit is fault-free. A recorded runtime worker Fault must be distinguished from admission of a reachable literal `.fault` in the checked baseline program; the runtime receipt was not re-reviewed in this source-only task.

The threadsafe contract is also not a pointer-disjointness test.

The Reference custody results establish slot/frame facts:

- `Values/Reference/ParallelReturn.lean:85–118`: whole-argument worker calls move selected caller slots into a worker frame and restore them on ordinary return.
- Lines 129–150: worker return updates commute on disjoint slot indices and preserve the sibling's captured slots. The theorem statement is about `Slots`; it does not assert that two physical buffers are disjoint or that all memory writes commute.
- Lines 152–167: dispatch refusal reaches the unstarted edge with the same caller/stack/memory.
- `Values/Reference/WorkerCaptures.lean:19–38` connects whole actual values to worker formals and proves the stated extra hidden captures vacant. It does not introduce physical address relationships.

Allowing overlapping read-only spans is consequently distinct from allowing the same actual slot in both arms. The existing `.Nodup` rule rejects duplicate slot capture even for a read-only type. Two distinct incoming slots can describe overlapping read-only ranges without violating slot custody.

## The public host-value machine does not encode cross-kind physical aliasing

`Values/Reference/Host.lean:9–10` represents span input as `Subarray UInt64`, and bytes/mutbytes input as `ByteArray`. `HostEntry.runObserved`, lines 87–92, inserts span words directly into a `.span` value, but assigns every byte input a fresh `regions.size` identity and appends its data to `Memory.regions`.

`Values/Reference/Primitive.lean:21–36` likewise has distinct `.span` and `.byteView` values. A byte view carries a region/start/length, while a span carries a word subarray. `Memory.regions`, line 99, stores only byte regions. A span load reads its word subarray (lines 270–274); byte stores update only the selected byte region (lines 280–289). There is no storage identity linking a span's words to a byte region. Even separately supplied byte inputs receive distinct region identities in the ordinary public host runner, although derived byte windows can share a region.

Thus this runner cannot be used to demonstrate that a physical mutbytes write changes an overlapping span read. Supplying corresponding initial values does not create aliasing. The reference schedule is serial (`Primitive.lean:16–17`; `Reference/Machine.lean:61–68` pushes ordinary calls), so native parallel race exclusion also does not follow merely from a successful reference run. The reference entry rejects reachable trusted foreign leaves at `Host.lean:69–70`; their behavior is not modeled by this runner.

## The physical loan model does cover word/byte overlap

`Memory.lean:13–26` defines allocation/start/length and disjointness in a common address unit. `Loan.compatible`, lines 205–206, means either disjoint spans or two read modes. A read-only declaration is not permission to overlap a writer.

`Values/ByteRanges.lean:10–16` maps host addresses into one flat address space, with lengths measured in bytes. Its `wordView?`, lines 36–56, converts word count to `count * 8` bytes, checks representable length and nonempty alignment, and marks the view read-only. `word_byte_covered`, lines 58–67, connects every byte of an in-bounds word to that byte extent. `compatible`, lines 239–244, allows overlapping read/read pairs; `admit`, lines 246–256, checks every unordered pair and validity. `no_conflict`, lines 266–270, derives absence of conflicting modeled events from compatible views.

A concrete arithmetic illustration, not an executed client: a one-word span at address 4096 covers bytes 4096–4103. A one-byte mutbytes view at 4103 overlaps its final byte and is incompatible; the same second view in read mode is compatible. Comparing the unscaled word count 1 with byte offsets would miss this overlap. The baseline physical model already performs the eight-byte conversion.

`Values/ByteCalls.lean:62–70` and `checked_join_loans`, lines 94–108, inherit compatible parent loans and prove compatibility for byte formals (`byteTy`, exactly bytes/mutbytes). They explicitly assume the parent's compatible loans; they do not establish those physical premises from slot distinctness. Their current type hypotheses use `isByteView`/`byteTy`, so they are not already a theorem about span captures.

`Values/ByteWindows.lean:48–63` likewise preserves an existing compatibility premise when narrowing, and lines 133–147 treat checked byte siblings as either read/read or statically disjoint. Bounds and narrowing alone do not establish that an arbitrary incoming span is disjoint from arbitrary incoming mutable bytes. `Values/Span.lean:7–16` projects an element-indexed subarray and lines 41–67 prove read/query correspondence; those pure word/subarray results are not a physical alias check.

## Boundary for the proposed change

No supported-source concurrent span/mutbytes counterexample was established at bb4a: span worker capture is currently excluded. A future incoming-span exception can use the existing physical model's read/read policy, but the argument must retain the distinction between element lengths and byte extents, and between disjoint slots and compatible backing storage. The reviewed public HostInput machine cannot witness cross-kind sharing; existing byte-call theorems do not automatically widen their hypotheses to span.

The physical entry/provider must supply live storage through the join, preserve the compatible-loan condition across all supplied views/results, and avoid writes through unlisted external aliases to active readonly storage. Pairwise entry descriptors cannot themselves control unrelated host threads or a provider's hidden aliases. These are the exposed model/host obligations, not a finding that an unfrozen candidate violates them. The native review traces the guards that implement those represented descriptor checks.
