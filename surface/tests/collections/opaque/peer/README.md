# Independently authored larger-of-two resource client

Jeff/Core Architecture wrote `fixture/larger_roundtrip.vive` from the public operations and types. This is the unchanged 869-byte source supplied at 11:10:31 UTC. Its helper borrows the owner, pushes and pops the chosen value, then the caller discharges the owner. The included provider has a private trap finalizer and a public settlement operation.

The author specified `Got(max(first, second))` on successful acquisition and `OpenDenied` if the first allocation is refused. The technical director subsequently froze the 192-case tape in `fixture/cases.json`. It crosses eight values (0, 5, 7, 11, 23, 42, 63, 64) for each input with allocation denial disabled, denial at attempt zero, and denial at attempt one. Inputs outside the 0..63 domain trap. There is one allocation on a valid input, so denial at attempt one leaves the successful result unchanged. All 192 tuples in the original Reference command match the provided ordering. Individual pre-run example tuples could not be recovered independently; the original source, author-stated rule, full tape and original physical rows are included.

Use the private source at `2f366d7277aafef63d3c9bad9bef01fac401aa71`, or the earlier `d552744349c5213f3c9e8eaea4e492d60d73d8bc`. Build the repository's `declarations` and `nativeC` Lake targets first. Point `--lake` at the pinned toolchain and select GCC and Clang with their installed sanitizer runtime. The output directory must be new.

```sh
python3 replay.py --repo /path/to/vive --output /tmp/larger-replay \
  --lake /path/to/lean-4.19.0/bin/lake --gcc gcc-13 --clang clang-18
```

On installations with a separate compiler-rt resource directory, pass `--sanitizer-resource-dir /path/to/clang/resource`. The receiver runs the checkout's Surface compiler and actual native C exporter. In each of the two lowering modes it compares 192 Reference results with 192 each under GCC and Clang. Shared mode also runs 192 ASan/UBSan calls. It checks refusal words, allocation attempts, released allocations, zero live blocks, and empty sanitizer diagnostics. The original Reference, GCC, Clang and sanitized outputs are in `recorded`. All seven streams matched literally in a fresh replay against `2f366d72` (384 Reference and 960 native calls). `recorded/original-f89-runner.py` preserves the original source that created the grid. `replay.py` is its portable one-program receiver. The existing 32-case vector allocator program remains a separate fixture.
