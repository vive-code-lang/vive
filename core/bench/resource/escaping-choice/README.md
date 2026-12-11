# A stored choice between two live resources

A producer returns either a Linux file or a connected Unix socket pair. The caller keeps that result while a second producer runs, then consumes the two results in reverse order. The file and the pair have different types, layouts and close procedures. Both values really cross a procedure return. The earlier [four-handler client](../read-continuations/README.md) dispatches on the current edge and needs no storage for an unselected alternative.

The library implements `Choice<L,R>` as a private mandatory resource with two typed buffers. One descriptor is empty and the other holds exactly one value. Occupancy identifies the branch. A constructor first reserves one slot, then moves the value into it. If reservation fails, its ordinary refusal edge returns the original value. `choose` consumes the wrapper, moves out the live payload and releases both empty descriptors. The client must explicitly consume or transfer a choice. [Library](choice.vive) · [Two-choice client](client.vive) · [Resource declarations](handles.vive)

## What the checker and Lean establish

An external caller cannot pack arbitrary buffers into the private carrier or discard a choice. An anchored `LateAck@slot` from the owned-read provider can pass through two ordinary procedures on the same root. Using `LateAck` as a stored generic argument is refused. The file and socket values in this experiment own their descriptors independently of a caller's lexical root. [Admission and refusal inputs](check.py)

Three Lean lemmas use the actual reference primitive operations. A successful put transfers an arbitrary value into the singleton, a refused allocation preserves its input slot, and consuming a well-formed left or right carrier returns the exact payload and releases one unit of capacity. In particular the retry edges in the take/release sequence are unreachable on those representations. These are primitive-sequence results for the library's carrier. Native compilation and the Linux provider are separately exercised. The provider assumes its setup, reads, writes and closes succeed, and the experiment injects refusals at the **carrier allocator**. [Proof](Representation.lean) · [Linux provider](provider.c)

## Native execution and physical layout

The same host functions create a memfd or a Unix stream socket pair, write a word, read it back and close each original descriptor. The observer checks that a closed descriptor immediately returns `EBADF`, records closure order by acquisition ordinal and counts every allocation requested by Vive. Rust uses `OwnedFd` inside an enum. C++ uses a move-only file descriptor inside `std::variant`. Each control also measures its declaration with unsigned 64-bit payload fields, matching the widths used in the Vive records. [Observer](host.c) · [Rust](control.rs) · [C++](control.cpp)

| Implementation on x86-64 Linux | Choice bytes | Alignment | With 64-bit payload fields | Auxiliary storage per constructed choice |
| --- | ---: | ---: | ---: | --- |
| Vive, two buffer descriptors | 48 | 8 | 48 | One allocation, 8 B for a file or 16 B for a pair |
| Rust 1.95, enum of `OwnedFd` | 8 | 4 | 24 | Zero allocator calls |
| GCC 13.3 C++20, variant of owning descriptors | 12 | 4 | 24 | Zero observed ordinary `operator new` calls |

All four combinations of file and pair ran with five pairs of input words, including wraparound. In each of the Clang 18.1.3 optimized and fatal ASan/UBSan Vive profiles, 20 complete calls returned the expected modular result. Each of 40 additional calls denied the first or second allocation and preserved the host output sentinel. Each profile acquired and closed 150 descriptors. A second-allocation refusal first consumes the original rejected second payload, then consumes the still-owned first choice. Both controls ran the same 20 successful calls, closed 60 descriptors each in the same order and made zero observed auxiliary allocations. [Replay](check.py)

The normal issuer is the sealed D57 `345fa285` checkout with the `64c40a5e` reviewed interface. It admits 16 procedures and emits 8,206 bytes of C. The standalone object for that output, excluding the provider and driver, contains 783 bytes of text at `-O3` and 1,226 at `-Oz` under GNU `size`. This experiment measures carrier layout, allocation behavior, ownership and code size. It has no elapsed-time samples. The comparison makes an inline tagged representation with one move-only payload a concrete target for further type-system work.

Run from `core/` with the [compiler built](../../../README.md#try-it), its matching Lean installation on `PATH`, Clang 18, Rust and a C++20 compiler on Linux. The default sanitizer build also needs the Clang runtimes. Pass `--sanitizer-cc gcc --cxx g++` to use GCC’s sanitizer runtimes and C++ compiler.

```sh
python3 bench/resource/escaping-choice/check.py . /tmp/vive-escaping-choice
```

## Inline alternative

The proposed type `Either<L,R>` stores exactly one live payload. Its constructor moves a payload into a vacant carrier. Matching requires two vacant result slots, consumes the carrier, initializes the slot for the selected arm and transfers control to that arm. A caller can hold as many independent choices as its ordinary frame allows. [Move rules and lowering](Inline.lean)

The model decides admission from slot occupancy. Lean proves admission is equivalent to having a well-typed step, each step has a unique successor, and every step preserves the multiplicity of an arbitrary resource identity. The tagged transition agrees with each admitted move. Root requirements follow the type of a hidden choice: both possible arms must fit the surrounding scope. Matching recovers the selected arm's own requirements. A nested-value theorem connects that rule to the roots the active payload can actually use. A known independently owned arm can leave its scope after matching, even if the alternative would have required a local root. These seven lemmas are about the proposed move and scope rules. They use at most `propext` and `Quot.sound`.

The emitter in the same Lean module generates a C tag and union for two concrete payload types. This prototype calls the generated constructors and matcher from a C client. The existing Core compiler continues to emit the two-buffer library above. The tagged-machine theorem relates the abstract representation to the move rules. The physical C layout, compiler and Linux provider are exercised separately. [File/socket client](inline-client.c) · [Nested client](inline-nested.c) · [Replay](inline.py)

On the same x86-64 host the file-or-pair carrier occupies **24 bytes**, aligns to eight bytes, and has a 16-byte payload area. Each of the optimized and fatal ASan/UBSan builds replayed the same 60 inputs. All 60 succeeded, including the 40 rows that request a carrier allocation refusal in the library. The inline carrier makes no allocation request at either position. Each inline build closed 180 real descriptors in the expected acquisition-relative order. A second instantiation stores either a word or a file-or-pair choice. It occupies 32 bytes and passed 20 calls with 15 real closes per build. The linked allocator observer saw no auxiliary allocation and detected its separate calibration allocation. The prototype object, including both consumers and excluding the provider and observer, reports 533 bytes of text at `-O3` and 565 at `-Oz`. Its source and entry points differ from the ordinary Core object above.

```sh
python3 bench/resource/escaping-choice/inline.py /tmp/vive-escaping-choice /tmp/vive-inline-choice
```

The [matched table workload](cost/README.md) measures construction, reverse consumption and release against the ordinary Core library, Rust and C++. It also isolates the cost of filling a spare scalar word on a mixed branch.



## Faults while a choice is held

A hidden alternative may cross a potentially faulting call if every possible arm has a legal disposer. A match narrows that check to the selected arm. The proposed rule asks the existing Core disposal checker for the permissions a generic caller must supply. Lean proves the condition in both directions for any finite list of alternatives. It also proves that a fault in the reference machine releases the child's live payload before the saved caller's live payload. Each payload can itself contain multiple resources. [Proof](Unwind.lean)

The ordinary Core client stores either a mandatory Linux file or an owning heap allocation. The file branch closes the descriptor explicitly before calling the child. The heap branch leaves its allocation live. The child can return normally on its refusal edge, or allocate its own storage and fault. A three-byte caller trace distinguishes those exits through the same native Boolean ABI. In the heap fault, the choice's old backing store is freed first, then the child's allocation and finally the caller's allocation. In the file fault the already closed descriptor is never revisited. Preventing the child from allocating follows the ordinary refusal path and lets the caller write its continuation byte. [Client](unwind.vive) · [Recorded calls](unwind-results.tsv)

The stock compiler refuses a possibly faulting call while the mandatory choice remains hidden. It also refuses the call when the matched file remains live. Its ordinary library choice is itself a mandatory resource, even when both payload types happen to have disposers. Conditional disposal of a hidden inline sum remains a design result.

The [recursive disposal proof](Nested.lean) follows a ticket stored in a child node. It also checks that an unused type parameter adds no disposal obligation. Run it and the unwind receiver from the same `core/` directory. The receiver accepts `--sanitizer-cc gcc`.

```sh
lake env lean bench/resource/escaping-choice/Nested.lean
python3 bench/resource/escaping-choice/unwind_check.py . /tmp/vive-choice-unwind
```
