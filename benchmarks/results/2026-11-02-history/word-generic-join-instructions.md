# Word and generic slice joins

On 256 rows of 256 words with a four-word separator, the post-unification generic clone cursor used 1,664,821 guest instructions. The specialized word join used 73,298, Clang++ used 95,125 and Rust used 68,789. All four returned the same digest over 66,556 output words. The generic worker executed 1,664,473 instructions itself and called the allocator once. The specialized worker executed 13,346 instructions itself, called the allocator once and made 511 copies in libc. This is the existing opportunity to copy contiguous words in a proved generic clone. [Issue #141](https://github.com/vive-code-lang/vive/issues/141)

| Checked word join | 4,096 empty rows, one-word separator | 256 × 256, four-word separator | 4,096 × 16, one-word separator |
| --- | ---: | ---: | ---: |
| Before bulk append, `590a8fd1` | 127,191 | 869,473 | 991,618 |
| First bulk append, `6ad9f112` | 196,816 | 72,026 | 336,249 |
| Skip the second walk over empty rows, `93f4907a` | 155,855 | 74,577 | 377,200 |
| Read the repeated separator once, `64e489ec` | 22,625 | 73,298 | 356,721 |
| Frozen before and after unification | 22,625 | 73,298 | 356,721 |

The last optimization applies when only separators contribute words. The 4,096 nonempty short rows still perform 4,095 single-word separator appends. Rust takes 283,812 instructions on that input. The paired elapsed and scalar-store controls track this separately. [Issue #235](https://github.com/vive-code-lang/vive/issues/235) · [Matched clock and intervention](word-join-placement.md)

The Intel Xeon Platinum 8573C replay matched all 112 original instruction counts and result digests across the four development stages. It reproduced all eight checked C units byte for byte. A later retained `ef33255f` capture confirms the 28 published bulk results. Each frozen compiler supplied its own standard library. The 28 before/after role and input pairs matched in guest instructions and full digest. The complete frozen word objects were byte-identical at 4,952 bytes, including 2,377 bytes of text. The generic objects were byte-identical at 4,352 bytes, including 1,929 bytes of text.

With the products prepared, the default two inputs took about 1.5 seconds on four worker CPUs. All seven original inputs took about 5.2 seconds per edition. Each interval includes allocation and one complete join. The host constructs input rows, checks the digest and destroys the result outside the interval. [Runner and commands](../../studies/stdlib/word_join_placement/README.md) · [All measured cells and object comparisons](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/stdlib/word-generic-join-instructions.json.gz)
