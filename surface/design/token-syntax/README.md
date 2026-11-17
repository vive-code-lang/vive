# A Surface syntax budget for production code

**Proposal.** Let authors state a procedure’s values, ownership and observable exits once. Let the Lean frontend choose the frame places, temporaries and branch destinations that implement it. Use the same expression and pattern rules for scalar code, borrowed views and affine values. Keep a direct spelling for operations whose physical sequencing matters.

The target is **at most 423,441 authored tokens** across the 682 physical production files in the [migration inventory](../../../benchmarks/results/2026-11-16-production-frame-lift/README.md). The reconstructed Core implementations cost 846,883 eligible tokens. The initial physical Surface transcription cost 962,562. Sixteen hand-authored module sketches cost 3,866 against 7,962 Core tokens, a **2.06× reduction on that sample**. Those sketches are design inputs. The qualified production implementations and their actual counts appear below.

## Production measurements

At the [production revision](https://github.com/vive-code-lang/vive/tree/eeddbbb740a9b6b24f42eb289e9dbdf46f5d2172), the eligible corpus uses **648,925 tokens**, or **1.3051×** as compact as Core. Reaching 2× requires removing **225,484 more tokens**. All 682 roots pass admission. Every paired procedure uses a logical Surface declaration. The 16 design-sample modules take 4,059 tokens against 7,962 in Core, or 1.96×.

| Production files | Files | Core tokens | Surface tokens |
| --- | ---: | ---: | ---: |
| Stdlib | 136 | 194,810 | 145,155 |
| DefraDB | 139 | 125,247 | 97,715 |
| FFmpeg | 407 | 526,826 | 406,055 |

Run `python3 surface/design/token-syntax/count.py --working-tree` to reproduce the count. It charges both shared transpose modules once across their importers, including their 1,742 eligible tokens. The checked-code comparisons include ownership, refusal edges and cleanup order. M5 and Xeon measurements cover HTTP dispatch, B-tree iteration, the previous scalar and transpose migrations, and the 117 suite workloads. The membership-guard and image-probe changes reproduced all 36 suite C workers and all affected native objects on both hosts. The preceding scalar migration reproduced all 177 inventoried public exports as C or complete native objects on both hosts. The row and packed transpose experiments reproduced their former C. The field and refusal-handler migration reproduced all 36 suite C workers, and three changed image exports retained identical objects on both machines. The preceding arithmetic migration reproduced the preceding C or entire native object for 540 exports on M5 and Xeon. Four standard suite workers changed C and retained their machine text on both hosts. The two Layer III entry points ran faster on all 28 targeted workloads on M5 and Xeon. [Runtime, compile time and rebuild time](../../../benchmarks/results/2026-11-16-surface-protocols/README.md)

## Count the work the author owns

Count complete files using `o200k_base`, including public and private signatures, imports, types, features, library helpers and error contracts. Remove comments, preserving strings, assembly operands and numbers such as AArch64 immediates. Keep ordinary blank lines. In ten named files, omit only the literal payloads of 27 fixed tables. These include MPEG/H.264 Huffman codebooks, AMR gains, VP8 codec data and Go’s Unicode print boundaries. Keep their declarations, types and uses. Keep application strings, HTTP and CBOR constants, short algorithmic tables, generated procedures, duplicated workers, unrolled instructions and handwritten assembly in the denominator. The data exclusions remove 41,624 of 888,507 comment-free Core tokens.

The baseline reconstructs the 134 bodies already in Surface at `5829dba0b` from their earlier Core definitions at `2d03dfdce`, using identical declaration headers. It compares those and the other 4,177 bodies to production Surface at `546ccd658`. Five ordinary Surface modules outside the physical inventory have no paired file and contribute to neither side. [Counter and exclusion list](count.py)

| Complete modules sampled | Core | Shipping Surface | Proposed Surface | Core / proposed |
| --- | ---: | ---: | ---: | ---: |
| Stdlib, 6 | 1,167 | 1,230 | 715 | 1.63× |
| DefraDB, 4 | 749 | 737 | 333 | 2.25× |
| FFmpeg, 6 | 6,046 | 7,029 | 2,818 | 2.15× |
| Total | 7,962 | 8,996 | 3,866 | 2.06× |
| Total excluding the largest module, FFmpeg image probes | 3,562 | 3,766 | 1,917 | 1.86× |

The sample deliberately covers byte parsing, partial outputs, owning containers, layout families, decision trees, a multi-export module and data-only declarations. The image probes account for 55% of sample Core tokens. It would be premature to extrapolate 2.06× to the corpus. After the exclusions, 56,472 Core tokens still sit outside procedure definitions. If those declarations keep their present spelling, the procedure budget is 366,969 tokens against 790,411 today, or **2.15× compression of complete procedures**. [Exact counted spellings for all 16 modules](sketches.md)

## 1. Express outcomes in the signature

Use `fn`, grouped parameter types, named multiple results, and indentation for statement blocks. A single expression can follow `=`. The final expression supplies the success result. A statement-only body with no result can fall through to success. Plain physical inputs retain their entry value on both exits. `val` explicitly passes a detached value. `edit` permits writes to the caller’s place. `take` consumes an input. A named error list after `!` identifies additional live places on refusal, including any recovered owner. A typed package contract can supply the signature for an implementation.

For example, DefraDB’s backward cursor consumes four word places on both exits. The invalid state returns an error **carrying action 4**. That differs observably from a successful action 4.

```vive
fn backward_next(take populated state indexed count: word) -> action: word ! action
  if populated == 0 return word(indexed == 0)
  match state
    0 => if count == 0 then 3 else 2
    1 => 3
    _ => fail 4
```

The complete module costs **67 tokens versus 184** in Core. The type and mode of the four inputs appear once. The frontend can derive when the input places become vacant from their use and the two exit shapes. It must still report an owner consumed on one path and required on another. Destructors, cancellation, externally observable cleanup order and retry policy remain author decisions.

A private helper may infer modes and fresh result types where its signature has a unique solution. Public signatures publish a stable interface. A module with many implementations of the same signature can write `signature probe(src: bytes, logical: word) -> score: word` once and attach `fn imagepipe_qoi: probe` to its body. Parameter names come from the signature and result names stay available for bindings and diagnostics. This shares a checked declaration with local lexical scope. It requires no filename convention, ambient dictionary or positional remapping sidecar. Severing the signature from the file would change the accounting: charge the authored interface and imports once to the project, and charge their inspection separately when measuring a single edit.

## 2. Make calls, projections and refusals compose

`name = expression` introduces or updates a local. The frontend infers its type from a definition, operation signature or expected result. A fresh result is a value expression. Two or more results destructure on the left. An `edit` actual is an addressable place. A temporary passed to a mutating Core helper must have a name if a subsequent expression observes its mutation. Thus the CRC worker can call `crc32_ieee_step8(edit index)?` and use `index` directly.

`?` takes the nearest refusal continuation. `or return value` gives one expression a local recovery. `on fail return 0` can give a lexical block of probes a common miss policy. Match on both outcomes when they return different live owners or failure data. For an explicit bound check, `guard p` follows the same refusal rule. A fallible call whose refusal the author can observe must select a disposition. Ordinary word arithmetic in the default checked mode retains its existing refusal semantics. A logical source file can explicitly declare `arithmetic wrapping` for subsequent procedures and resume `arithmetic checked` when needed. `+%`, `-%`, `*%` and wrapping shift spellings carry the Core word behavior where required. Syntax or optimization cannot silently substitute checked arithmetic for wrapping arithmetic.

For DefraDB’s uvarint decoder, both `width` and `value` are live on refusal. Initialize both to zero before reading byte zero. After decoding the prefix, publish the expected width and accumulate directly into `value`. If byte three is missing, the caller receives that width and the prefix already accumulated. Prechecking the whole input, or staging every result until normal return, changes the API. Checked assignment also has its own publication point. In `value = old + next()?`, failure before the sum is accepted must preserve the previous destination, including when it aliases `old`. [Decoder sketch](sketches.md#portsdefradbuvarintreadvive)

For owned and borrowed fields, project the typed place directly. An expression such as `vector_slice(&boxed.data, 0, boxed.data.len)?` creates a temporary field loan. The returned view remains rooted at `boxed`, as declared by `slice<T>@boxed`. The checker can end the temporary loan on either continuation. Moving an affine field still needs a destructive projection such as `move boxed.data`. An unsettled owner or an ambiguous loan origin requires an explicit pattern or origin. In the pop-if example the refill operation can retry the original tail on refusal. Shortening that loop to unconditional propagation would change the program. This is the hardest sample, **158 → 147 tokens**. [Ownership sketches](sketches.md#corestdvector_pop_ifvive)

Two constructs would target larger owned containers.

- **A projected call on a record.** Where `BTreeMap` owns its node, entry and link stores, `tree.grow(cap)?` should resolve to an ordinary method whose receiver borrows or edits precisely those fields. Its declaration contains the field projection once. The frontend can open the record, bind disjoint places, end the key loan before moving the key, and rebuild the record on each required exit. The failed call retains the field updates its callee actually made. Restoring the record’s shape must never roll back those updates. This is particularly relevant to B-tree insertion, which probes for a duplicate before allocating and returns the key and value on refusal. [Insertion implementation](../../../core/std/btree.vive)
- **Value constructors for intermediate ownership states.** A scan and a visit can share one generic record definition for their backing while exposing different result types. Pattern matching opens each state once and returns exactly the resources named by that arm. Use ordinary library definitions for protocols such as iterating until a drain is empty. Infer temporary read loans and mechanical scalar clears. Keep explicit releases whose timing a provider can observe. Charge the state definitions, methods and public outcome patterns. [Hash-map drain and visit procedures](../../../core/std/owned_hash_map.vive)

## 3. Express iteration, decisions and layout families directly

Use element and half-open index iteration, ordered `match` arms, tuple assignment and short-circuit predicates. A point read, a full-window check, and a streaming loop have different failure timing. A foreach over an immutable view can load one element per iteration with a known extent. A parser exposing partial writes or results keeps a checked access inside the loop. These constructs lower to SSA values and explicit Core edges. A tuple binds after its right-hand sides have been evaluated in source order. Explicit edits and moves occur at the underlying operation’s documented success or failure point.

Make byte layout a typed operand. For example, `dst.u32(big_endian)[4*i]? = weights[i]? * qscale` describes a checked, unaligned 32-bit store at a **byte offset**. In this physical interface zero selects little endian and nonzero selects big endian. Its operand range, bit truncation and refusal behavior come from the underlying place operation. A runtime endian value stays dynamic. A constant instantiation specializes during lowering. The complete DNxHD worker goes from **179 to 73 tokens**, including the upfront source, destination and scale guards.

Use ordinary reusable functions when they capture real repeated work. One length-safe `bytes.at(offset, pattern)` predicate expresses many image signatures. It returns false on a short match, supports unaligned data and uses no heap allocation. The sample charges its full body, a rounding helper, the common probe signature, all 28 original procedure bodies and their imports to the image-probe module. Decisions with multiple scores still spell their order and recovery rules. That module goes from **4,400 to 1,949 tokens**. Simply invoking a new unexplained `probe_image_format` primitive would move the algorithm outside the count.

For closed families, a typed `static for` over literal cases can generate ordinary named declarations. In G.711 the two rows name μ-law and A-law and provide their different polarity flag. They generate the same public maps with their actual tabulation widths and keep distinct expansion and encoding formulas. All variant names, constants and bodies are charged. Lower each template once per referenced substitution, keep source locations for the template and its row, and preserve the published names. A new codec rule belongs in that module. The compiler needs tuple destructuring, static instantiation and ordinary lookup. [G.711 sketch](sketches.md#portsffmpegg711vive)

## Frontend implementation order

1. **Logical signatures and call binding.** Extend the existing signature and call-plan elaborators with grouped types, explicit place modes, result lists and named refusal payloads. Intern each resolved signature per module. Use the same elaboration for a package implementation and its standalone physical declaration. Infer locals from expected types and unify generic arguments against actual places. At ambiguous joins, report the two source origins and request the missing annotation. Retain a public signature for recursive call groups whose types are underdetermined. [Frame declarations](../../../core/Vive/Surface/Frame/Declaration.lean) · [Call planning](../../../core/Vive/Surface/CallPlan.lean)
2. **Typed destinations and edges.** Give expression lowering an expected destination and two continuations. Construct one shared cleanup block for equivalent live-owner states where cleanup order is also the same. Use ordinary Core loan and exit checking for the final graph. Reuse the existing destination-passing frames, including the temporary needed for checked addition. Add tuple projections, short-circuit pattern guards, scoped recovery and precise failure-result publication here. Preserve `invoke` and explicit continuation labels for bodies that genuinely share an irregular control-flow graph. [Frame lowering](../../../core/Vive/Surface/Frame/Expressions.lean) · [Place statements](../../../core/Vive/Surface/Frame/Statements.lean)
3. **Views and static families.** Resolve projected fields, scalar layouts and iteration from types. Lower a static range or family in time proportional to the body plus the emitted specializations, sharing signature/type substitution and source maps. A runtime range stays a loop. A large declaration or dynamic endian choice must never cause the frontend to enumerate possible values. Keep record moves and borrow roots visible to Core. Emit ordinary worker bodies so the existing optimizer and Clang can specialize and vectorize them.
4. **Use the failures to choose the next abstraction.** The stdlib sample reaches 1.63×. Before expanding syntax, independently author untouched B-tree insertion/merge, hash-map disjoint-borrow, UTF-8 cursor and media transform procedures. Test whether field projection and outcome patterns express their actual custody and cleanup decisions. If authors still repeat a protocol, factor that typed protocol into the stdlib and count its definition. A change to glyphs alone cannot close that gap.

## How to establish 2× and keep runtime parity

- Count the whole eligible corpus as a ratio of token totals. Also report each subsystem, ownership-heavy and parser-heavy cohorts, and the largest outliers. Publish the exclusion list and denominator alongside the result. Count generated-code recipes, helper bodies, signature families and external authored inputs on the side that uses them. Keep public field names, error payloads and API semantics intact.
- Compare the public interface and both continuation graphs for each migrated procedure. Exercise success, refusal after a partial write, aliasing and owner return through a real caller. Byte-identical worker C or machine text is strong evidence when the lowering matches. If a higher-level idiom changes code, rerun the affected worker and caller using paired native inputs on M5 and Xeon. Keep slower or semantically divergent lifts out until the frontend or library addresses the underlying cause.
- Measure frontend elaboration separately from native runtime. Reuse the production 64/256/1,024 procedure scaling workload, then vary branch joins and the number of actual generic instantiations. Record package cold build, no-op and one-helper edit times. Compare checks and rebuilt workers as well as elapsed time.
- Measure complete agent edits separately from authored source size. Charge retrieved interfaces, failed patches, compiler diagnostics and queries on the same tasks. A common signature used by twenty functions saves source tokens. If agents have to fetch it repeatedly to understand a mutation, those retrievals still cost tokens.

Run `python3 surface/design/token-syntax/count.py` with the project’s `tiktoken` environment to reproduce the corpus and sketch counts from Git. The 2× authored-source target remains open for the eligible production corpus. End-to-end agent edit cost is a separate measurement.
