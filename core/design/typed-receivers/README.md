# Mutable control storage at a generated host entry

The owning Rust facade passes an inline receiver to a hidden C entry. That entry copies the receiver into a fresh local, calls the checked worker and copies the updated control back on success or refusal. If the C compiler must allow the output pointer to alias the original receiver, it may keep spills and stores that the generated Rust caller never needs. The emitter marks the receiver pointer `restrict` when it can account for every access in the call. [Host API rules](../../spec/SPEC.md#experimental-owning-rust-host) · [Emitter](../../Vive/Core/HostOwnedExport.lean) · [Build a Rust facade](../../tools/host_owned/README.md)

## Why the access is exclusive

To review a proposed change to `stagedReceiver`, follow the receiver’s bytes through three steps.

1. The entry reads the inline control through the receiver parameter. The Rust method supplies a separate result location. The Slot form checks each required live or vacant state before calling C.
2. The worker receives the local copy. It may inspect a slot descriptor, copy an occupied payload from its backing allocation and clear its occupancy flag. The provider must supply live, correctly sized backing. Both the element bytes and the flag bytes must be disjoint from the inline control, including when that control is part of a larger object. Copying an opaque Rust value transports its representation without dereferencing the pointers inside it.
3. The wrapper writes back through the same receiver parameter on either outcome. For a modified object, a read through an independent pointer would break the exclusivity promise. An allocator callback that reads the original receiver through a captured pointer is one counterexample. [C11 draft, section 6.7.3.1](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf#page=141)

The emitter classifies the entire specialized graph, including refusal branches. Other arguments can be words or opaque outputs populated only on success. The admitted instructions operate on words, pack or unpack values, inspect owned slot descriptors, take a slot, or call checked workers without byte windows. A borrowed slot, foreign leaf, fault, allocation, destructor or unclassified operation keeps the receiver unqualified. The raw C entry runs its own preflight. A caller bypassing the generated Rust method must supply the same disjoint storage as the facade.

## Checked and measured scope

In the [access model](WindowAccess.lean), `staged_receiver_ok` proves exclusivity for finite traces where each access has a known origin and stays within its designated storage. `slot_subobjects` proves the data and flag bounds at arbitrary stride. `two_windows_insufficient` demonstrates why checking only the top-level parameters misses a third pointer reading a modified receiver. Source review connects the emitter to the model’s premises. Rust pointer validity and C compilation remain trusted.

From `core/` after [setting up the toolchain](../../README.md#try-it), check the proof and print its axiom dependencies.

```sh
lake env lean design/typed-receivers/WindowAccess.lean
```

### Original host measurements

The following qualifications compare generated methods at the time of the emitter change. For the full account, see the [recorded comparison](https://github.com/vive-code-lang/vive/blob/6110b259231a82b4e64c41c01f124ffa4aa8aaa2/core/design/typed-receivers/README.md#checked-and-measured-scope).

Two admitted packages supplied 18 exported methods. The candidate changed four hidden definitions, each by the receiver qualifier alone. All raw definitions, workers, manifests, layout headers, geometry and rendered Rust code matched the original. Under Clang 18.1.3 on x86-64 with C11, `-O2 -fPIC`, hidden function sizes were:

| Method | Original bytes | Candidate bytes |
| --- | ---: | ---: |
| Page take | 368 | 268 |
| Page next | 239 | 115 |
| Queue take | 114 | 101 |
| Queue echo | 67 | 15 |

The first Page client used the actual Defra pagination library with a 64-byte Rust stand-in for Doc. Four pages covered both pop directions, wrapped occupancy, both Rust calling forms, invalid output occupancy, and empty or wrong-phase refusal. Every returned payload retained its allocation identity and all 33 values dropped exactly once. The independent Packet client moved and dropped 25 values, retained allocation refusal, and checked ten invalid raw calls and three allowed read-only aliases.

A second client linked the original production-profile Rust query crate from the DefraDB pagination study. It used the crate's nominal `query::Doc`, destructor, allocator and deallocator. Each of four original/candidate and ordinary/sanitized combinations inserted 33 documents. All 19 documents returned from the four pages retained the addresses of their field array, document ID string and schema-version string, together with their nested JSON and document metadata. Link maps identified the selected generated Page archive and the Rust provider in each executable. The ordinary executables contained the Page take and next sizes shown above.

The clients produced identical outcomes with the original and candidate emitters under ordinary Clang and GCC 13 native-C ASan/UBSan. The Rust portions used ordinary Rust in both profiles. The real-Doc client called the generated Rust facade directly. No database request, query speed or whole-program size was measured for this change.
