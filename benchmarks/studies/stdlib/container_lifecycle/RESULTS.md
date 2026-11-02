# Checked collection lifetimes on Xeon

The five ordinary historical selections took 3.1–3.5 seconds from a prepared cache. The four-arm released-library selections took 5.2–6.1 seconds. Each native child constructs a real map, set or deque, performs the selected operations, destroys it and returns its checked result. The larger schedules use both link layouts, 4,096 and 65,536 entries, and separate word and two-word owning values. All runs used a Xeon Platinum 8573C, Clang 18.1.3, Rust 1.88.0 and Lean 4.19.0.

| Comparison | Layout-specific cells | Admitted groups | Native children | Target per timed child |
| --- | ---: | ---: | ---: | ---: |
| Original scored programs, fresh full schedules | 416 | 3,104 | 8,971 | 175 ms |
| Historical client and library with both frozen compilers, Clang++ and Rust | 416 | 3,328 | 17,852 | 60 ms |
| Same client with each compiler's released library, Clang++ and Rust | 336 | 2,688 | 13,948 | 60 ms |
| Independent released-library repeats of candidate baseline gaps | 72 | 576 | 2,932 | 60 ms |

The original material contains 14,828 unique physical child records. The capacity transfer repeated the original 1,824 records byte for byte. The incomplete equal-repeat calibration completed 39 of 80 cells, and the contended empty-guard attempt scored zero groups. Both retain their recorded admission decisions. Four historical compiler source trees and seven client snapshots were reconstructed from public Git and compared against all 1,291 original file instances.

All 18 held-source checked object pairs and all 36 linked ELF pairs matched byte for byte across the pre- and post-unification compilers. The two capacity and empty-guard panels use the same four held clients under a fixed compiler, which accounts for their shared 80 cells. The historical empty-guard change was in the emitter. It removed 24,585 guest instructions from a 4,096-entry reserved empty owning set, both on its first call and per call over 64 repetitions. The corresponding word control kept its original count.

With each compiler's released library, 13 of 14 checked object pairs and 26 of 28 linked ELF pairs matched. Only the private insertion helper in the owning-set capacity client changed. It grew from 2,312 to 2,316 machine-code bytes inside an unchanged 3,551-byte text section. The outer export and destructor were byte-identical. Across all ten inputs, two seeds and both layouts, post/pre ratios ranged from 0.975 to 1.020.

## Released-library comparisons

Each range below spans two independent seeds and both link layouts. Ratios use paired native times for the complete collection lifetime. Marked instructions and peak requested bytes come from separate executions of the same linked work.

| Operation | Post-unification time / independent baseline | What the controls show |
| --- | --- | --- |
| Empty owning set reserved for 4,096 keys | 17.16–18.10× Clang++, 131.39–135.36× Rust | Peak requested bytes were 167,936, 34,792 and 139,280 respectively. The insertion helper does not run. |
| Fill, clear and refill a 65,536-entry owning map | 1.336–1.348× Clang++ | The filled control took 1.064–1.077×. One layout measured 3.82/3.56 ms for fill and 7.07/5.28 ms with refill. The Rust refill took 7.59 ms. |
| Reserve 4n, delete alternating keys and shrink a 65,536-entry owning map to a floor of n | 1.119–1.149× Clang++ | Vive, Clang++ and Rust peaked at 22,151,168, 4,839,528 and 16,908,320 requested bytes. The owning-set version took 1.314–1.357× Clang++. |
| Close a 65,536-entry word-map drain unread or after 16 entries | 1.070–1.092× and 1.082–1.102× Rust | Reading 16 then closing added 967,160 guest instructions over the filled control in Vive and 130,584 in Rust. Both keep their backing. The checked close calls the iterator and drops each remaining entry. |
| Construct and destroy a reserved 4,096-entry owning deque | 1.391–1.456× Clang++ | This control opens no drain. Vive, Clang++ and Rust peaked at 135,168, 100,080 and 98,304 requested bytes. The Rust control took 93.2 µs against Vive's 90.3 µs in the first layout. |
| Yield every word from a wrapped deque | 1.267–1.330× Rust at 4,096, 1.328–1.356× at 65,536 | The complete-range case has no unread words or survivors. The 4,096-word filled control took 9.81 µs in Vive and 9.74 µs in Rust, against 12.06 and 9.44 µs for full yield. |
| Close the middle half of a word deque after 16 reads | 1.589–1.708× Rust at 4,096, 1.615–1.676× at 65,536 | This case retains both outer ranges. Closing the same range unread also reproduced the Rust gap. |

The complete released-library screen has 43 baseline comparisons at least 5% slower on both placements and both seeds. The historical-library screen has 37. The C++ and Rust controls return the same logical values and preserve the same capacity floor and two-word owners, with their own standard-library representations. Guest instruction totals and allocation counts measure different costs from elapsed time. In particular, the owning map's refill was slower than Clang++ despite fewer guest instructions and fewer allocation calls.

The confirmed library work is tracked by operation. The resize study covers the cost of moving a partly occupied table. The drain study separates closing unread word-map entries from refilling an owning map. [Sparse resize #288](https://github.com/vive-code-lang/vive/issues/288) · [Word-map drain close #289](https://github.com/vive-code-lang/vive/issues/289) · [Owning-map refill #290](https://github.com/vive-code-lang/vive/issues/290)

The deque study separates construction of an already reserved owning ring, complete forward yield of every word, and cleanup of a partially consumed range. [Reserved owning deque #291](https://github.com/vive-code-lang/vive/issues/291) · [Complete word yield #292](https://github.com/vive-code-lang/vive/issues/292) · [Partial range close #103](https://github.com/vive-code-lang/vive/issues/103)

The capacity controls retain the original owning-map backing, reserved word clear and empty-set construction scopes. [Owning-map backing #99](https://github.com/vive-code-lang/vive/issues/99) · [Reserved clear #125](https://github.com/vive-code-lang/vive/issues/125) · [Empty set #126](https://github.com/vive-code-lang/vive/issues/126)

[Run the studies and choose a source or compiler](README.md). [Read the normalized scope, provenance and per-input grades](qualification.json). [Inspect every paired case, marked export and allocation observation](measurements.json.gz).
