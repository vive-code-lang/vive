# Marked child reversals and ordered partitions

The original workers prepare an owning vector or ordered collection, start Callgrind at the operation, then stop it before checking the complete returned digest. The three normal commands select one original input per source and provider. Add `-- --full` to replay every input. The matching elapsed schedules and their separate before/after compiler and native controls are in the [ordered-interval study](../ordered_intervals/README.md).

| Normal command | Original marked inputs | Prepared default on Xeon |
| --- | ---: | ---: |
| `./benchmarks/bench study stdlib-child-reversal-source-marks` | 20 | 6 observations, 1.45 s |
| `./benchmarks/bench study stdlib-ordered-partition-source-marks` | 24 | 4 observations, 1.12 s |
| `./benchmarks/bench study stdlib-reversal-width-control-marks` | 32 | 8 observations, 1.81 s |

The source builds reproduced all 76 original instruction counts and complete digests. The 44 child-reversal and partition observations also reproduced from the retained executables. Six rank-based inputs were measured in two independent original processes per input. The scalar/unrolled and vector controls retain all 32 original profiles and both source-generation recipes. Their eight earlier executables were absent from the retained inventories. [Original cases](original.json.gz) · [Source qualification](qualification-linux.json) · [All fresh observations](measurements-linux.json.gz).

For the 16,384-word split reversal, the first checked source used 159,778 guest instructions and its selected successor used 53,318. The original Clang++ and Rust controls used 73,771 and 12,341. Applying the original eight-word vector exchange to the selected emitted C reduced its count to 14,392 on the same input. The four-word explicit unroll used 45,123 and the four-word vector exchange used 20,536. These are matched instruction counts for the historical exchange loop.

Use the same `--cache` for these commands and the elapsed study to reuse their historical source builds. `--repo` selects the Vive Git checkout, and `--rustc`, `--cc`, `--cxx` and `--lake` select the toolchain. The original Clang 18 and Rust 1.88 controls are retained separately from the reconstructed Vive compilers.

Both shipping compilers measured 14,392 guest instructions for the original 16,384-word split into two equal children, compared with 12,341 in Rust and 73,771 in Clang++. The marker includes the split call and both reversals. Construction, the final digest and destruction are outside it. The earlier checked source measured 53,318. Changing only its generated swap loop to the eight-word control reduced it to 14,392. At 65,536 words with one whole-root reversal, the shipping checked pair measured 57,383, Rust 49,189 and Clang++ 294,945. All twelve source-built products returned the recorded digest for their input. [Shipping instruction observations](shipping-word-reversal.json) · [Range validation and movement issue](https://github.com/vive-code-lang/vive/issues/145)
