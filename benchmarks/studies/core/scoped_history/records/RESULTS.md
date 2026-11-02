# Record validation, joined workers and registered callbacks

The frozen Core compilers emitted the same C worker body for all four scalar record procedures. Across 61 native input shapes, none became at least 5% slower in both seeds on either machine. The largest slowdown present in both seeds was 4.5% on Apple M5 Max and 1.0% on Intel Xeon Platinum 8573C. Each result includes the two checked issuers, Clang C++ and Rust, 32 rotating input addresses and 12 paired blocks per seed. [Raw measurements and full grades](qualification.json.gz)

## What the original optimizations bought

The prior compiler walked complete six-byte records. The fitted worker calculates the final applicable row and reads the surviving fields there. With 4,096 complete rows, the original generic C worker for `last_record` took 1,224–1,247 ns on M5 and 1,741 ns on Xeon. The fitted worker took 2.08–2.15 ns and 3.59–3.62 ns, respectively. Clang C++ took 2.12 ns and 3.83–3.85 ns. Rust took 2.12–2.15 ns and 4.04–4.05 ns. The borrowed Rust emitter had its own short-input and available-room threshold experiments. Its 4,096-row generic candidate took 1.89 ns on M5 and 3.44 ns on Xeon. [Original compiler phases](issued/leaf/roles.json) · [Borrowed Rust controls](issued/rust/roles.json)

The joined parent crosses a real pthread launch and join. On 65,536 complete records, `two_loops` took 54–58 µs with the original parent and 18–20 µs with the selected parent on M5. On Xeon it fell from 84–86 µs to 32 µs. When the source branch skipped the worker, the same change took the M5 parent from 35–38 µs to 214–215 ns and the Xeon parent from 55 µs to 39–40 ns. The experiment held the pthread adapter and five output words fixed across roles. It includes scans before and after join, two scans, a conditional join, worker-local validation and a partial parent record. The complete Xeon 72-shape, 13-block cohort ran with both Clang and GCC across the five original arms. The two-host comparison also ran both frozen issuers, with 546 observations per seed. [Original parent programs and hosts](joined)

Each frozen issuer on each host passed 51,000 exact scalar reference frames, including 979 refused inputs, 6,000 linked-worker updates and swaps, and 6,000 published worker rows. The joined parent grade exercised 640 actual dispatches. These included 50 failed starts, 216 with both workers, 173 with neither, 111 right-only and 90 left-only. The historical runtime header reconstructed from public Core produced identical machine objects for all 64 M5 and 128 Xeon comparisons. [Checked reference inputs](source/reference_states.tar.xz) · [Historical runtime header](source/historical-runtime.patch)

## Where partial rows still cost time

The optimizer can publish one common short exit directly. If the first and second field failures publish different values, C lowering resumes the scalar procedure from the last reached row. The two interventions kept the public wrapper and original timer. Each passed 48,000 differential inputs, including every live output. Each table entry gives the candidate/current time paired by block across the two seeds.

| Shape and intervention | M5 Max | Xeon 8573C | Xeon guest instructions / conditional branches per call |
| --- | ---: | ---: | ---: |
| `last_field`, only two input bytes available, direct short exit | 0.608× / 0.614× | 0.730× / 0.727× | 54.25 / 14.31 → 46 / 11 |
| `root_partial`, final field truncated after 4,095 complete rows, dispatch by residual length | 0.771× / 0.808× | 0.881× / 0.882× | 72 / 15 → 60 / 12 |
| `last_field`, all 4,096 rows complete, same early guard | 1.089× / 1.092× | 1.037× / 1.031× | Full-row control |

On the two-byte input, current Vive took 2.64 ns on M5 and 4.32–4.49 ns on Xeon. The direct short exit took 1.60–1.63 ns and 3.25–3.26 ns, respectively. The compiler can use the checked field-exit transfers to select the right published word from the residual length. The complete-row control shows why the placement of that dispatch matters. [Checked plan](../../../../../core/Vive/Core/Optimize/RecordValidation.lean) · [C renderer](../../../../../core/Vive/Core/Native/RecordValidation.lean) · [Interventions](controls.py) · [Marked counter receiver](instructions.py) · [Partial-row lowering issue #198](https://github.com/vive-code-lang/vive/issues/198)

The link-length procedure provides a separate instruction-count control. An unsigned nonempty multiple-of-12 test saved two instructions and one conditional branch on generic Xeon, from 34/7 to 32/6. The public C++ control also took 32/6 and Rust took 30/6. An identical checked link worker linked in a different object position reached the same Xeon wall time as the unsigned intervention. The elapsed difference therefore cannot isolate the cost of the two instructions. [Exact counter profiles](qualification.json.gz)

## Compiler and object footprint

Each Xeon seed measured 460 fresh nativeC processes across five inputs and four issuers. Child wall, CPU, user/system CPU, peak RSS, emitted C bytes and both downstream object text extents are separate fields. Reissuing the two historical compilers reproduced all ten original C units byte-for-byte with the original symbol `vive_subject`. The 96-field scan illustrates how source and native size can diverge.

| 96-field procedure | Emitted C bytes | Clang 18 object text bytes | GCC object text bytes |
| --- | ---: | ---: | ---: |
| Historical prior | 45,547 | 2,653 | 1,784 |
| Historical fitted | 80,654 | 2,776 | 1,887 |
| Frozen before | 48,649 | 2,776 | 1,887 |
| Frozen after | 48,652 | 2,776 | 1,887 |

The frozen C differs by three bytes because the runtime include name changed. On both hosts the native scalar worker bodies match. [Compiler observer](footprint.py) · [Fresh export and object measurements](qualification.json.gz)

## Complete records and link extents

A complete six-byte scan can test the number of required records against the number that fit and publish its success result directly. For 4,096 complete records on M5 Max, that change used 0.907× and 0.902× current time for `last_field`, 0.891× and 0.847× for `root_partial`, and 0.829× and 0.850× for `last_record`. Xeon times ranged from 1.003× to 1.046× current. On Xeon the first two complete exits fell from 57 and 58 instructions to 53 each. The Rust controls used 47 and 50. [Complete fitted exit issue](https://github.com/vive-code-lang/vive/issues/214) · [Complete exit intervention](controls.py) · [Marked complete cases](complete-counts.json.gz) · [Two-seed clocks](qualification.json.gz)

For the content-independent link validator, the current worker tests whether the byte extent fits in a signed word before using divisibility by 12. A whole-domain unsigned divisibility control kept the same ABI checks. On 64 complete links it used 0.892× current time in each Xeon seed, and 0.894× and 0.892× on the truncated input. Both shapes fell from 34 guest instructions and seven conditional branches to 32 and six. Clang C++ used 32 and six, and Rust used 30 and six. The measured M5 change stayed within 2% on those two shapes. [Unsigned link extent issue](https://github.com/vive-code-lang/vive/issues/215) · [Link procedure](source/vector_records.vive) · [Unsigned extent intervention](controls.py) · [Marked and elapsed observations](qualification.json.gz)

## Installed Regolith vector callbacks

The Linux release comparison installed each selected vector implementation into the pinned Rust storage crate and built its five actual clients. Ten fresh releases passed 1,437 complete callback results, 8,192 deep merges, 2,048 tall merges and both marked allocation observers. The full 19-block run measured 15 original callback/size/truncation combinations in each seed. A separate replay of the eight complete archived releases also passed their original storage tests and the full callback oracle. The recorded releases and fresh vector installations have different application composition. [Installed vector source](callbacks/vector.patch) · [Original acceptance outputs](callbacks/oracles.tar.xz)

For the 1,024-link full merge, the fresh before/after checked validators took 3.80–3.82 µs and 3.79–3.80 µs. C++ took 3.82 µs and the borrowed Rust validator took 3.80–3.84 µs. Decoding each field through C FFI took 5.68 µs, or 1.49× the same post-unification validator with field decoding in Rust. The historical `c-both` installation reproduced this direction at 5.74–5.78 µs. The complete archived release comparison separately reproduced 3.89–3.92 µs for the certified extent check and 5.67–5.70 µs for both crossings. These timings cover the installed vector callback and its Rust caller. [Original callback timer](callbacks/vive_vectors_measure.rs) · [Per-block observations](qualification.json.gz)
