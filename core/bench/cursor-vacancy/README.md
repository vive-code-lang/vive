# Cursor vacancy behavior and custody

The [typed cursor client](holdouts.vive) exercises four ownership paths. The test checks 40 histories independently of optimizer decisions.

- Four successful reads followed by four keeps restore the original buffer. A helper that inspects the cursor refuses before the first keep and succeeds after it. A fifth keep of an independent resource must refuse and leave that resource with its caller.
- A branch joins one hole with two holes. The first keep always succeeds. The next keep inserts the extra owner only if a hole remains.
- Reading a second cursor cannot provide space in the first cursor.
- A call fills the passed cursor's last hole. Its caller must then retain an independent resource when its keep refuses.

A call that receives only the residents preserves the cursor's known vacancies on
both returns. A call that receives the cursor also retains the count on each
return for which the checked forwarding analysis proves the cursor unchanged. For operations without a write summary, the analysis can also
preserve the count when every operand is disjoint from the cursor. The
[shared vector callback checks](../vector-dedup-by/README.md) exercise these
calls with a comparator or a disposer that can refuse.

Modes 0, 2, and 3 use nondisposable `Pending` resources wrapping two-word owners. Mode 1 uses owning tokens so discarding the second read leaves equal slot liveness at the join. Seeds include both ends of the unsigned word range. The Python oracle uses ordinary lists and predicts the digest, allocation-attempt count, and complete ordered owner-drop trace. The native allocator tracer checks exact token identity, payload, double release, and zero live allocations. Every case also runs in the actual Reference interpreter, whose CLI exposes the status and digest rather than its internal drop trace.

From `core/`:

```sh
python3 bench/cursor-vacancy/check.py
CC=clang python3 bench/cursor-vacancy/check.py --sanitize
```

`--sanitize` adds all 40 ASan/UBSan cases with sanitizer recovery disabled to the native and Reference checks. To test an isolated compiler with its matching library and runtime:

```sh
VIVE_CORE=/path/to/isolated/core VIVE_NATIVE_C=/path/to/nativeC \
  CC=clang python3 bench/cursor-vacancy/check.py --sanitize --out /path/to/scratch/cursor-vacancy
```

`VIVE_CORE` defaults to this checkout's `core/`. `VIVE_NATIVE_C` defaults to its `.lake/build/bin/nativeC`. The harness stages the authored fixture and the selected Core's ordinary `std/compaction.vive`, preserving the fixture's relative import. Generated source, C, binaries, raw outputs and `results.json` go only to `--out`, which defaults to ignored `.research-cache/cursor-vacancy` at the repository root. `commands.jsonl` preserves each invocation's arguments, working directory, exit status, stdout and stderr. The suite uses the supplied Vive compiler and does not run performance timings.

The workers infer the types of fresh cursors and items from their sources. `peek` binds a scoped `compact.last(cur)?` loan. Each worker names the extra offer so a refused keep can settle that same item. Unexpected failures enter a self-loop and time out. Static iteration creates separate loop targets for incompatible ownership states. Allocation refusal is outside this suite's scope. The checks make no assertions about source text, guard counts, or which sites the optimizer admits.
