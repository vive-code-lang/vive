# Sorted prefix and extrema over record slices

The archived slice-order study builds two-word key/ID residents, runs 64 queries on varying interior views, and observes which original resident wins each tied minimum or maximum. The local copy of its checked workload and ordering library comes from revision 230051d1a0, including the carried-loop implementation. Small cases use 16 or 256 residents. The 4,096-entry original compared carried and indexed loops on the same inputs.

The indexed table compares the indexed Vive worker with Clang and Rust. The carried table compares two Vive loop implementations on the same extrema queries. Both are historical paired results. The allocation record covers the complete lifecycle in each language. These files retain the original records from revision `230051d1a0`. [Indexed ratios](evidence/indexed-ratios.tsv) · [Carried ratios](evidence/carried-ratios.tsv) · [Allocation audit](evidence/allocations.json)
