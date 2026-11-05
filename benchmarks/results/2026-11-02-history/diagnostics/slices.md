# Vive standard library slice diagnostics

The Xeon screen contained 48 slice kernels, one input per kernel. I checked executable text, read-only data, relocation records and imported runtime symbols for all 48. On the 19 inputs whose preview gap reached 1.15× against any arm, I ran nine independently launched timing processes per arm, with three samples in each process. All four implementations produced the same complete fixture digest. The comparisons below use the frozen workloads and target objects. Diagnostic C variants lived in scratch.

The native target was an Intel Xeon Platinum 8573C with Clang 18.1.3 and Rust 1.88.0. The preview ran on logical CPU 84. Independent timing and placement experiments ran on CPU 94. Compiler inputs were b5df8260c before unification and c6014b6e7 after it. These exploratory results supplement the suite’s formal timing and confidence intervals.

## Compiler comparison

Forty-five kernels emitted identical executable text, constants and relocations before and after unification. None of the 48 references a function in the separately linked Vive runtime object. The three code differences occur in cached words, projected owners and settled owners. Across all 13 inputs of those three kernels, 12 independent processes per arm gave median post/pre ratios from 0.943 to 1.057. The per-shape measurements are in [the slice summary](slice-summary.json).

The mutable-chunks preview reported 1.49× post/pre. Its executable code, constants and relocations match, and the independently launched median was 167 ns on both compilers. The stable owning sort, minimum selection and general predicate split also emit identical code.

## Cached-key word sort

The scattered input sorts the 496-word suffix of a 512-word buffer by the key in each upper word. The marked operation builds the key/index cache, orders it with the word radix path, and applies cycles to the original suffix. Both issuers compile the same 33 procedures. The substantive emitted C change removes seven redundant store-bound guards in merge, histogram/prefix/scatter and permutation. Reinstating all seven in scratch gave 4.86 µs against 4.68 µs post and 5.06 µs pre on a separate fresh-process probe. Individual guard variants gave 4.72–5.30 µs.

The preview’s retained pair measured 4.54 µs pre and 11.57 µs post. Across 16 fresh process layouts per issuer, process medians spanned 4.50–10.67 µs pre and 4.55–10.01 µs post. Holding virtual code, heap and stack addresses fixed and pairing both issuers on the same physical backing gave a median ratio of 1.006× over 20 page sets, with a range of 0.872–1.149×. Each backing used three independently shuffled processes per issuer and five samples per process. On the same slow backing, sweeping 0–3,968 bytes of spacing in 128-byte steps between the existing key cache and radix scratch moved both issuers across almost the same 4.7–8.8 µs range. Both issuers are sensitive to backing and scratch placement. The specific cache or memory-ordering event remains unmeasured.

The timing unit for regression analysis should include independent process layouts. One retained process per issuer can repeatedly measure a single slow or fast placement. Independent process launches capture the variance between layouts.

## General predicate splitting and equality splitting

Both split entries use the same n=257 input and separator from the first resident. Each visits the same 257 probes, returns the same two group lengths and checks the same full group/probe digest. The general API uses the checked pull/answer/finish protocol. The dedicated equality API scans contiguous prefixes directly. The comparison measures the marked operation, with allocation and teardown outside.

| Resident type and operation | Vive pre | Vive post | Clang++ | Rust |
|---|---:|---:|---:|---:|
| Word general | 670.7 ns | 670.9 ns | 78.2 ns | 106.9 ns |
| Word equality | 106.1 ns | 105.2 ns | 106.9 ns | 104.4 ns |
| Owning general | 886.9 ns | 886.7 ns | 240.6 ns | 471.7 ns |
| Owning equality | 209.1 ns | 208.3 ns | 216.3 ns | 417.6 ns |

At 257 words the general Vive kernel executes 4,439 guest instructions and 517 data reads in the marked operation. The dedicated path executes 1,353 and 262. Native Clang++ general uses std::find_if and takes 1,000 instructions and 277 reads. Rust general takes 1,621 and 273. Both Vive paths preserve their respective instruction streams across unification. The same gap scales from n=64 through n=4,096. Route proven equality uses through the equality API, and preserve arbitrary, stateful and fallible predicates on the general interface.

## Minimum selection

The input is a 496-word mixed suffix with rank zero. The endpoint scan in core/std/slice_unstable_by.vive carries the winning index, reloads its word on each candidate, and updates the index through vv_select. In the x86 output the forced conditional move makes each winning index feed the next dependent load. Each variant below checked every registered selection input, including the unaffected selection paths.

| Scratch variant | Median ns |
|---|---:|
| Frozen Vive post | 1535.5 |
| Hoist bounds guards only | 1536.0 |
| Branch instead of forced conditional move | 450.8 |
| Carry incumbent word with winning index | 519.2 |
| Branch and hoist guards | 322.3 |
| Specialize word min/max direction and carry incumbent | 115.7 |
| Clang++ std::nth_element | 436.6 |
| Rust select_nth_unstable_by | 125.2 |

Native Callgrind counted 6,484 instructions, 996 reads and 995 conditional branches for the original endpoint. Rust used 2,504/505/566. The direction-specialized scratch variant gave 2,608/504/565 in the earlier marked driver. Hoisting bounds checks alone cut the instruction count substantially while leaving wall time unchanged. Restrict direction/value specialization to a known pure typed comparator. A general comparator can inspect identities and refuse.

## Interior ranks, word joins and ordered ranges

On the mixed 496-word suffix, the stock interior selector made 3,392 comparisons and 3,027 swaps, including 11 group-of-five fallback stages. Giving its cheap pivot an unlimited budget reduced that to 1,681 comparisons and 1,679 swaps, and time fell from 5,457 to 2,979 ns. The same change increased the mountain input from 6,838 to 32,301 ns and raised swaps from 3,893 to 30,895. The duplicate-rich input finished in one partition without using the fallback. An improved pivot must preserve the adversarial safeguard.

The generic and bulk word-join workers produce the same 268-word digest for four 64-word parts. In the first clean Xeon cohort the measured operation took 298.6 ns through the generic worker and 57.1 ns through the bulk worker. Clang++ took 81.5/81.6 ns and Rust 49.6/49.5 ns with the same inputs. For 64 four-word parts the Vive times were 391.3/400.9 ns.

The clean V2 ordered-set control at 128 entries measured 3,959/5,218/1,843 ns for Vive/Clang++/Rust construction and disposal. Each additional bounded alternating range cost approximately 303/67/47 ns. Comparing sixteen full walks with one gave 1,848/436/301 ns per additional walk. Vive requested two additional heap buffers per nonempty range. Both controls reused their tree storage.

At 64 long ordered packed keys, constructing and disposing of the tree without querying cost 7,932/6,043/3,705 ns in Vive/Clang++/Rust. Each additional 64-query pass added about 4,144/2,387/3,173 ns, compared with 2,017/2,116/2,849 ns on short keys. Each query pass includes decoding and materializing the key before its bound probe. [Matched inputs, counters and timing samples](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/diagnostics/slice-ordered-phases.json.gz)

## Other control gaps

* **One-step rotation.** The stdlib reverses two subranges, then reverses the full child. Saving one element and moving the rest once brings a 256-word rotation from 60.4 to 35.2 ns, alongside Clang++ 35.1 and Rust 36.3. For owning descriptors, the same change gave 45.7 ns from 112.1, alongside Clang++ 418 and Rust 47.9. Each variant passed every registered input and preserved the full digest.

* **Word contains.** A hit at the final element of 257 words takes 157.5 ns with the original scalar comparison and 157.5 with a plain scalar loop. A four-probe loop takes 64.7 ns and a 16-word mask takes 53.4 ns. The Clang++ control takes 69.7 ns using an unrolled scalar search. Rust takes 37.5 ns, and the actual state_query symbol broadcasts a word into zmm0, compares eight words with vpcmpeqq and tests the mask with kortestb. This is a pure word equality specialization.

* **Stable owning sort.** The tied-key suffix has 176 residents with live two-word payloads. The Vive comparator checks both IDs against a runtime forbidden value. Clang++ and Rust compare ranks for these valid inputs. Removing just the two refusal tests on those inputs brought Vive from 3,952 to 3,241 ns, against 1,949 ns in Clang++ and 1,934 ns in Rust. Instrumenting the original algorithms gave Vive 1,096 comparisons, 2 allocations and 2,816 requested bytes. Clang++ used 1,160/1/2,816 and Rust 1,370/1/5,632. Vive constructs two index buffers, merges indirect ranks and applies cycles. On sorted, reversed and all-tied suffixes it used 175 comparisons and zero allocations.

  Valgrind could not decode an instruction in the native AVX-512 stable-sort region. A separately compiled x86-64-v3 comparison covered the full region. Vive pre and post used 69,441 guest instructions, 22,672 reads and 15,164 conditional branches. Clang++ used 36,330/8,457/4,749 and Rust 35,436/7,262/2,290. These are instruction counts for the v3 rebuild. The wall times above are from native target objects.

## Fresh-process timing survey

Each cell is the median in nanoseconds of nine independent process medians. The layout-sensitive cache row needs the paired experiment above. The table covers the 19 flagged preview inputs and is independent of the formal suite timing.

| Case | Pre | Post | Clang++ | Rust |
|---|---:|---:|---:|---:|
| std-slice-bound-select-minimum | 1535.4 | 1535.5 | 441.5 | 128.5 |
| std-slice-cached-words-scattered | 5131.6 | 6324.4 | 6000.2 | 5435.8 |
| std-slice-chunks-word-windows-three | 374.3 | 374.3 | 485.3 | 303.1 |
| std-slice-edit-owners-forward | 123.2 | 122.8 | 101.7 | 170.2 |
| std-slice-edit-words-forward | 44.5 | 44.4 | 37.6 | 36.3 |
| std-slice-fill-words-interior | 30.9 | 30.9 | 25.8 | 25.6 |
| std-slice-iter-owner-forward | 401.4 | 401.3 | 332.0 | 470.0 |
| std-slice-iter-word-forward | 305.6 | 305.6 | 260.5 | 313.4 |
| std-slice-join-words-many-short | 405.1 | 406.6 | 871.5 | 346.3 |
| std-slice-match-word-contains-tail | 142.9 | 157.6 | 69.5 | 37.2 |
| std-slice-mutable-chunks-chunks | 166.6 | 166.6 | 129.6 | 125.0 |
| std-slice-mutable-split-forward | 306.5 | 309.1 | 182.4 | 204.7 |
| std-slice-ranges-owner-separate | 60.3 | 59.4 | 84.8 | 35.5 |
| std-slice-rotate-owners-one-left | 112.7 | 120.2 | 400.8 | 47.1 |
| std-slice-rotate-words-one-left | 59.9 | 59.9 | 35.3 | 35.8 |
| std-slice-sort-words-mixed | 4474.2 | 4394.7 | 3850.3 | 3373.4 |
| std-slice-split-owner-single-separator | 887.1 | 887.0 | 233.1 | 454.8 |
| std-slice-split-word-single-separator | 670.6 | 670.7 | 77.9 | 105.4 |
| std-slice-stable-residents-tied-suffix | 3958.9 | 3948.3 | 1949.2 | 1995.6 |

## Reproduction

Run the inventory beside these diagnostics against the stock build on either host. It reads the list of products, linked providers and compiler revisions from `build.json` and compares the generated machine objects directly. For objects that call into a changed Vive runtime, it reports `runtime_dependent` unless the kernel or a reachable provider already differs. The report distinguishes code and constant bytes, zero-initialized storage sizes, symbol offsets, imported names, unwind data and relocations. Pass `--kernel std_slice_cached_words` for one entry. The benchmark module’s [diagnose command](../../../README.md) shows the generated C, assembly and their differences.

```sh
python3 benchmarks/results/2026-11-02-history/object_inventory.py "$build_dir" --output inventory.json
```

The placement replay uses the original pre/post `std_slice_cached_words` objects. On a Linux x86-64 host, pin one available CPU and provide the stock build directory. Use `--smoke` to check fixed addresses, allocation sizes and the expected digest before a full run.

```sh
taskset -c "$cpu" python3 benchmarks/results/2026-11-02-history/diagnostics/cached_sort_placement.py \
    "$build_dir" --output cached-placement.json
```

Each pair maps the same backing file for its heap and pthread stack at fixed virtual addresses. Both executables are linked at fixed code addresses. A resettable allocator keeps the three allocations at matching offsets and can insert space immediately before the 9,984-byte radix scratch. Each process warms 64 calls, then measures five batches of 221 calls. The replay checks the full suffix digest on every call. It shuffles three independent processes per issuer across 20 backings, then sweeps the fastest and slowest backings twice for each spacing. All backing files and generated executables live in a temporary directory for the duration of the experiment. An independent run of the published driver on the same Xeon measured 1.019× across a new set of 20 paired backings. [Replay samples](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/diagnostics/cached-placement-repeat.json.gz)

The public [slice summary](slice-summary.json) contains the reported medians, object comparisons and counter measurements. The [raw samples](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/diagnostics/slice-samples.json.gz) retain the independent timing processes, both heap experiments, input-size sweeps, instruction-level variants and comparator/allocation counts behind those summaries.

## Dense word split on M5

The two stock M5 runs measured dense splitting 2.72× and 2.10× slower after unification. The complete worker and clock objects are byte-identical. Linking the unused pre- or post-unification runtime object puts the worker entry at 0x590 or 0x5e0 and moves the clock helpers by the same 80 bytes. Both compiler issuers produce byte-identical complete dylibs when they share the runtime object and link name. Across the whole suite, 390 of 445 M5 kernels and 388 of 445 Xeon kernels had identical compiled code, data, relocation records, symbols and reachable providers. [M5 object inventory](objects-m5.json) · [Xeon object inventory](objects-xeon.json)

On M5, the placement replay uses the same 257-word allocation and stack for each arm. It shuffles the seven arms in nine blocks at twelve buffer offsets in each of eleven fresh processes. Each block warms 64 calls, measures 512 calls with the original clock and checks the full digest on every call. Interposition verifies one allocation and release of the same 2,056-byte buffer per call.

| Paired comparison | Median ratio | 95% process bootstrap |
| --- | ---: | ---: |
| Original post / original pre | 2.419× | 2.050–2.615 |
| Pre kernel, post layout / pre layout | 2.375× | 2.253–2.571 |
| Post kernel, post layout / pre layout | 2.532× | 2.366–2.666 |
| Post / pre kernel, fixed pre layout | 0.982× | 0.918–1.015 |
| Post / pre kernel, fixed post layout | 0.995× | 0.993–0.998 |
| Two labels calling the same address | 1.000× | 0.999–1.002 |

The slowdown follows the linked layout with either issuer's worker. A further instruction-alignment sweep could separate the worker loop from the adjacent clock and call stubs. The replay also retains 66 runs of the stock driver with its default allocator, across the two originals and four common-layout links. [Raw samples, addresses and checks](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/diagnostics/dense-split-placement.json.gz)

Run the placement replay on a Mac from a stock benchmark build. Add `--smoke` for a shorter check.

```sh
python3 benchmarks/results/2026-11-02-history/diagnostics/dense_split_placement.py \
    --built "$build_dir" --output dense-split-placement.json.gz
```
