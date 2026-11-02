# Prepared Vec splice instruction counts

Five original source treatments each compare checked word-vector splice with Rust 1.88 on 18 geometries. Both vectors exist before the first Callgrind marker. The marked operation opens the splice, folds the removed words in order, installs the replacement and finishes the iterator. After the stop marker, the original client folds every resulting word in reverse order and returns a 64-bit witness. The receiver computes that witness independently for every run.

The ordinary command uses a one-word front replacement at 4,096 words and a growing middle edit at 65,536 words. Use `--all` for all nine shapes at both sizes, `--check-only` for witness checks without Callgrind and `--archived-only` for the original counters. The source build uses the public Git revisions in the historical input, Lean 4.19, Clang 18, Rust 1.88.0 and Valgrind. Set `--rustc`, `--cc` or `--lake` when the matching tools have a different local name. The first invocation builds and caches the issuer and actors. The six measured defaults took 1.34–1.64 seconds with their actors prepared.

```sh
./benchmarks/bench study stdlib-vector-splice-original-marks
./benchmarks/bench study stdlib-vector-splice-exchange-marks -- --all
./benchmarks/bench study stdlib-vector-splice-single-drain-marks
./benchmarks/bench study stdlib-vector-splice-f8-marks
./benchmarks/bench study stdlib-vector-splice-3b8-marks
./benchmarks/bench study stdlib-vector-splice-prepared-controls -- --all
```

The five historical products supply 180 original marks. The fresh Linux replay runs each archived ELF and each source-rebuilt ELF on all 18 inputs. The checked C, both objects, archive and linked checked function body matched the original bytes at all five stages. The complete Rust host programs differed after relinking. Five 4,096-word middle edits per archived executable changed by 32 guest instructions in libc’s copy routine. Three relinked stages changed by 48 on the same five edits. All 360 fresh witnesses matched. [Original counts and source pins](inputs/history.json.gz) · [Fresh marks](samples-linux.json.gz) · [Object comparisons and qualification](qualification-linux.json)

The sixth selector measures 72 new pre-unification, post-unification, Clang++ and Rust marks on the same prebuilt geometries. It uses the existing C++ erase/insert implementation, releases the donor before the stop marker and resolves shared-library symbols before measurement on all four arms. The linked native timing cases include construction, the final fold and disposal. [Native splice cases](../../../cases/stdlib/vectors/std_vector_splice/case.toml)

Both frozen issuers consumed the same instruction count on all 18 shapes. At 65,536 words the checked middle remove, grow and insert used 1,136,919, 749,206 and 650,890 instructions, versus 376,995, 189,011 and 188,995 for Rust. A word-only diagnostic kept the original three reversals and checked each reversed range once. It reduced those counts to 973,074, 552,592 and 552,580. A cycle rotation with a contiguous move for a one-word side further reduced removal and growth, while insertion used 577,194. Each diagnostic passed 30,107 valid small edits and 63 refused ranges. These counters isolate resident movement on word vectors. The original generic source also supports owned elements. [Rearrangement source](../../../../core/std/rearrange.vive) · [Collection investigation #105](https://github.com/vive-code-lang/vive/issues/105)
