# Bounds-checked loop specialization

A Vive procedure that transforms two owned buffers often needs to report a short input or destination after it has already written part of the result. The ordinary compiler can test the requested count against both input lengths once. When it fits, the compiler emits a copy of the loop where proved loads and stores need no bounds branches. If it does not fit, the original checked blocks run and preserve the first failure and every preceding write. The source needs no annotations. [Checked transform](transform.vive) · [Compiler selection and proof](../../../Vive/Optimize/LoopVersion.lean)

The compiler considers one specialized body per direct leaf procedure, up to 24 instruction blocks. It looks for an unsigned less-than test inside a backwards control-flow edge and at least two unresolved accesses using its index. The count must be a word at entry, and each of the one or two selected buffers must already be an owner. The solver starts with the extent facts supplied by the entry test and intersects them across incoming edges. Only an access at the same owner and index in the emitted instruction can consume its proof. Changing the count kills its fact. A check on a third index stays where it can still fail, even inside the specialized body. [Bounds solver](../../../Vive/Optimize/Bounds.lean) · [Native renderer](../../../Vive/Native.lean)

For two distinct slots, the successful guard proves both owners are nonempty and their banks differ. The native adapter allocates each nonempty owner separately. On compilers that support it, Vive passes that information to the vectorizer through `__builtin_assume_separate_storage`. Other compilers receive the same two control-flow paths. The proof covers the Core machine and the selected indices. C emission, the allocator and the C compiler remain part of the trusted backend. [Core allocator](../../../runtime/runtime.c) · [Clang builtin semantics](https://clang.llvm.org/docs/LanguageExtensions.html#builtin-assume-separate-storage)

## Workload and reproduction

The procedure reads each source word, multiplies by three, adds seven with unsigned wraparound, then writes it to the destination. It returns the number written, the first failure reason and the last computed word. A short destination can therefore expose a source read past the last completed store. When both buffers run out on the same iteration, the source load fails first. The regression runner compares every output and cell, with guard words around each buffer, on 1,100 combinations of lengths and requests, including `UINT64_MAX`. It also runs a modified loop that really fails inside the specialized body after a write, and one whose entry count is overwritten before use. [Oracle and regression cases](check.py)

The timed boundary takes two independently allocated buffers that already exist. It includes the call, Vive's row setup, the entry guard, the transformation and its three outputs. Every trial warms the same input, then repeatedly invokes the separately compiled function. Allocation, input generation and verification are outside the timer for all implementations. Rust and C++ use a clipped loop over the common prefix and reproduce the first failing operation. Each implementation must pass the same 1,100 cases before timing. [Vive adapter](adapter.c) · [Rust](transform.rs) · [C++](transform.cpp) · [Timing driver](driver.c)

From `core/`, run the following with built compilers and their matching runtime directories.

```sh
python3 bench/optimizer/loop-version/check.py
python3 bench/optimizer/loop-version/run.py \
  --baseline "$BASE/nativeC" --baseline-runtime "$BASE/runtime" --baseline-revision "$BASE_REV" \
  --candidate "$CAND/nativeC" --candidate-runtime "$CAND/runtime" --candidate-revision "$CAND_REV" \
  --cpu "$CPU" --out /tmp/vive-loop --records /tmp/vive-loop/records
python3 bench/optimizer/cursor-bounds/compile.py \
  --compiler "$BASE/nativeC" --compiler "$CAND/nativeC" --source bench/optimizer/loop-version/transform.vive \
  --cpu "$CPU" --out /tmp/vive-loop-compile
```
