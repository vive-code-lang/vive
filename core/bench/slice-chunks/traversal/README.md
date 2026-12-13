# Traversing resident slice windows and chunks

Each query walks a prebuilt slice of 4,096 or 65,536 elements. The payload is either a word or a separately allocated two-word owner. Each returned range contributes its length and whether its endpoints compare equal. The Vive workload shares this loop across windows, ordinary chunks and exact chunks. It borrows both endpoints through the returned view and visits the remainder of an exact cursor after exhaustion. Both languages use a common C driver. The [build script](measure.py) selects the traversal worker from the manifest that accompanies the generated C. Fixture construction and destruction run outside its query interval. Reference and the [slice iterator workload](../../slice-iter/README.md) share a [Vive input builder](inputs.vive). [Vive workload](workload.vive) · [Rust workload](stock.rs)

At 65,536 elements the table gives median Vive time divided by Rust time, with the clock linked first and then the workload linked first. The original run admitted 768 of 1,044 pairs. Each admitted process had at least 98.07% CPU time relative to wall time, with no busy ticks on the sibling CPU. All 96 allocation audits recorded zero allocations or frees inside the query. [All 96 cells and quartiles](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/slice-chunks/traversal/results/paired-rust.tsv) · [Allocation counts and digests](results/allocations.tsv)

| Traversal | Words | Two-word owners |
| --- | --- | --- |
| Forward windows of 1 | 10.064 / 10.058 | 17.535 / 17.760 |
| Forward windows of 3 | 1.253 / 1.252 | 0.764 / 0.757 |
| Alternating ends, windows of 8 | 1.251 / 1.179 | 0.712 / 0.647 |
| Forward chunks of 1 | 17.604 / 17.690 | 22.151 / 22.194 |
| Forward chunks of 3 | 1.464 / 1.463 | 1.022 / 1.024 |
| Alternating ends, chunks of 8 | 1.685 / 1.682 | 1.053 / 1.121 |
| Alternating ends, reverse chunks of 3 | 1.267 / 1.263 | 0.959 / 0.964 |
| Forward exact chunks of 3, then remainder | 2.041 / 2.038 | 1.035 / 1.040 |
| Alternating ends, reverse exact chunks of 8, then remainder | 2.146 / 2.240 | 1.067 / 1.073 |

The two endpoints of a singleton are always equal. In this workload Rust takes about 10.9 µs for the full singleton traversal with either payload type. The digest can be computed without inspecting the resident values in these cases.

The timer ran at `2276952c`. The normal Draft 42 compiler generated identical C for both roots at `15091402`. The two ordinary Vive object text sections matched the originals. With the source directory mapped back to its original name, all eight timed executables matched byte for byte. Build or check the ordinary controls with `python measure.py --out /tmp/vive-slice-traversal`. Supply `--cpu` to time the paired cases on a dedicated physical core. [Source and compiler pins](results/sources.json)
