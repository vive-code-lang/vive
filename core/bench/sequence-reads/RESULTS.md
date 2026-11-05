# Borrowed sequence reads

Source `6727d9d` ran on an Intel Xeon Platinum 8573C. Each sample covers four full construction, rotation, traversal and destruction cycles. Each workload ran in 24 blocks on CPU 30. All six Vive/Rust/C++ orders appeared four times per workload. The 192 blocks had matching digests across the three languages. All 24 allocation audits balanced and counted exactly one two-word allocation per element.

The table gives the median paired Vive/control elapsed time, followed by its inclusive interquartile range.

| Collection and traversal | Elements | Vive/Rust | Vive/C++ |
| --- | ---: | ---: | ---: |
| Deque sequential | 4,096 | 1.151 [1.125, 1.195] | 0.909 [0.894, 0.925] |
| Deque permuted | 4,096 | 1.148 [1.127, 1.194] | 0.899 [0.878, 0.935] |
| Deque sequential | 65,536 | 1.079 [1.046, 1.120] | 0.806 [0.787, 0.871] |
| Deque permuted | 65,536 | 1.102 [1.048, 1.156] | 0.824 [0.792, 0.848] |
| List forward | 4,096 | 0.940 [0.925, 0.975] | 0.850 [0.823, 0.864] |
| List reverse | 4,096 | 0.934 [0.922, 0.968] | 0.836 [0.822, 0.854] |
| List forward | 65,536 | 0.941 [0.912, 0.978] | 0.833 [0.771, 0.881] |
| List reverse | 65,536 | 0.952 [0.912, 1.008] | 0.852 [0.811, 0.886] |

Vive reserves sparse storage for both containers. Rust reserves its deque and allocates linked-list nodes as elements move from front to back. These allocation and layout differences contribute to the measured totals. At 65,536 owners the deques took 7.9–10.2% longer than Rust. The lists took 4.8–5.9% less time at the median, with the reverse traversal’s interquartile range extending above parity.

[Timing rows](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/sequence-reads/results/timings.tsv) · [Allocation rows](results/allocations.tsv) · [Environment](results/environment.json)

The original driver checked the sum of allocation calls against frees, then wrote the free count in both total columns. A separate replay of the 24 retained audit binaries reproduced every total and digest. The replay records malloc, calloc, and first allocations through realloc separately. [Allocator call replay](results/allocator-calls.tsv)
