# Queries on prebuilt shared slices

This experiment measures a repeated query on the same two live inputs. One common C driver constructs the inputs before its monotonic start time, calls the checked Vive worker or stock Rust through the same bridge, and destroys the fixture at process exit. Both arms use eight-byte words or sixteen-byte owning descriptors with independent two-word payloads. The prefix and suffix have half the haystack length. The no-query control returns a constant in 2–3 ns at the larger size. [Fixture bridge](bridge.c) · [Rust fixture](stock.rs)

The Vive benchmark resolves `query` by its source declaration in the checked specialization. The generated C workload matched the input used for the full-lifecycle experiment for both payloads. Rust uses the standard slice methods. Across the size and layout controls, 768 native and Rust executions matched the expected answer. All 64 allocation audits counted zero allocation or release during the calls. Twelve Valgrind runs also checked fixture teardown.

The table shows median paired **Vive elapsed time / Rust elapsed time** at 65,536 elements, with the clock linked first and then the kernel linked first. We retained eight balanced pairs per cell. Across both sizes, 512 of 591 attempted pairs passed the declared 175 ms admission interval with at least 98% CPU/wall and zero sibling ticks. Compilers were clang 18.1.3 and rustc 1.88.0, both targeting x86-64-v3. Timed source `d5196080ccd0556ea173379bc9b02d5791e79a10`.

| Query | Words | Two-word owners |
| --- | ---: | ---: |
| Return a constant | 0.989 / 0.933 | 0.994 / 1.196 |
| Find the last key | 2.235 / 2.224 | 0.479 / 0.536 |
| Match prefix | 3.754 / 4.997 | 0.968 / 0.987 |
| Match suffix | 3.754 / 3.753 | 0.984 / 0.980 |
| Last prefix key differs | 3.754 / 4.996 | 0.981 / 0.998 |
| Strip a matching prefix | 4.274 / 3.752 | 0.985 / 1.001 |
| Check ascending order | 3.027 / 1.538 | 1.458 / 1.444 |
| Check a final inversion | 3.026 / 1.541 | 1.444 / 1.453 |

The full-lifecycle experiment also includes building, summing and destroying both inputs. Its lower large-input ratios do not carry over to prebuilt word comparisons. Here the stock word-prefix and suffix executables call `bcmp`, while the checked Vive worker loads and tests one pair of words per iteration. These observations apply to this hot input and these binaries. [All paired quartiles and elapsed nanoseconds](results/query-ratios.tsv) · [Timed allocations and digests](results/query-allocations.tsv)

Run `python measure.py --out /tmp/slice-query` for controls or add `--cpu <logical-cpu>` for the paired clock. Use the selected Vive build and its Lean library path.
