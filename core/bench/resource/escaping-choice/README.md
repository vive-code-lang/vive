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

Run from a checkout with a built Core, its matching Lean installation on `PATH`, Clang 18 with its sanitizer runtimes, Rust and a C++20 compiler.

```sh
python3 bench/resource/escaping-choice/check.py /path/to/built/core /tmp/vive-escaping-choice
```

