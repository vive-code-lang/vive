# Selection, ordering and prepared string edits

The source replay reproduced all 537 original Callgrind instruction counts on a Xeon Platinum 8573C. The seven bounded selectors cover 50 marks and took 0.96–3.85 seconds each during concurrent qualification. Each client checks its complete return frame after the marked operation. The full selection panels cover 4,096 and 65,536 words. The resident panels cover 17, 257, 4,096 and 65,536 elements.

For 65,536 ascending words, the endpoint scan reduced minimum selection from 4,195,248 to 852,070 guest instructions and maximum selection from 3,146,064 to 852,071. Rust used 376,922 for each. Middle-rank selection stayed near 2.10 million in both checked editions, against 1,154,071 in Rust. [Checked minimum selection](https://github.com/vive-code-lang/vive/issues/94)

The resident comparator panel includes 204 calls. Its declared and explicit rank-only comparators agree exactly in 28 of 51 geometries. A third comparator reads two IDs and a direction, so its additional work can be measured separately. The three interior-rank treatments then expose how the input order affects the selection cost. For the middle rank of 65,536 residents, their guest instructions are shown below. [Interior selection](https://github.com/vive-code-lang/vive/issues/140)

| Checked source or control | 23 distinct keys | Organ-pipe keys |
| --- | ---: | ---: |
| Released sampled pivot, `fb0161a99` | 3,995,112 | 3,571,090 |
| Resampled pivot, `e55dbc3f3` | 7,677,915 | 2,392,284 |
| Four lengths of partition credit, `616016718` | 6,035,357 | 22,624,287 |
| Rust 1.88 | 2,065,891 | 4,538,386 |

The string experiment covers four edits on 4,100 bytes and two on 65,540 bytes. It runs both the raw C++ `std::string` edit and a C++ caller that checks the UTF-8 boundaries inside the mark. Vive, Rust and both C++ roles agree on the entire output, including capacity. The twelve fresh C++ counts reproduce the original observations. The native text suite separately times the pre- and post-unification operations on both hosts. [Indexed UTF-8 edit](https://github.com/vive-code-lang/vive/issues/179) · [UTF-8 range movement](https://github.com/vive-code-lang/vive/issues/180)

An initial replay of the twelve retained executables reproduced 532 counts. Five complete frames matched with small count differences. Keeping each executable unchanged and varying only the byte length of its first process argument produced six observations per case. The original length reproduced all five counts. The normal selector now uses that same length when invoking its fresh executables. [All source and executable controls](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/stdlib/scoped-rank.json.gz) · [Run and diagnose individual cases](../../studies/stdlib/scoped_rank/README.md)
