# Mixed-endian native page conversions

All four arms converted the same six-byte records into separate payload and marker spans. Each run checked the exact accepted or refused prefix, all output bytes, and three surrounding guards. The eight original tapes range from one record to 8,192 records. Two independently shuffled 12-block runs on each host compared pre-unification Vive, post-unification Vive, Clang C++ and Rust.

Each cell below gives the paired median for seed 4107 and then 7112026. Ratios below one favor post-unification Vive.

| Page tape | M5 post/pre | M5 post/C++ | M5 post/Rust | Xeon post/pre | Xeon post/C++ | Xeon post/Rust |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| one | 0.958 / 1.057 | 0.961 / 1.026 | 0.849 / 0.888 | 1.000 / 1.004 | 1.001 / 0.996 | 0.868 / 0.866 |
| four | 0.991 / 1.011 | 0.803 / 0.829 | 0.792 / 0.803 | 1.024 / 1.021 | 0.751 / 0.754 | 0.861 / 0.857 |
| full-page | 1.002 / 0.989 | 0.676 / 0.691 | 0.709 / 0.717 | 1.000 / 1.137 | 0.927 / 0.936 | 1.046 / 1.214 |
| wide-page | 0.989 / 0.992 | 0.650 / 0.652 | 0.725 / 0.725 | 0.995 / 0.889 | 0.953 / 1.037 | 1.124 / 1.129 |
| helper-fails | 0.973 / 1.006 | 0.669 / 0.706 | 0.705 / 0.723 | 0.981 / 0.881 | 0.970 / 0.855 | 1.041 / 1.061 |
| partial-src | 0.986 / 1.001 | 0.670 / 0.667 | 0.714 / 0.723 | 1.002 / 1.002 | 0.950 / 0.950 | 1.052 / 1.047 |
| partial-dst | 0.994 / 0.979 | 0.670 / 0.671 | 0.720 / 0.706 | 0.999 / 1.002 | 0.906 / 1.018 | 1.053 / 1.194 |
| partial-tags | 0.988 / 0.989 | 0.670 / 0.675 | 0.713 / 0.719 | 1.003 / 1.135 | 0.946 / 0.957 | 1.050 / 1.193 |

The M5 pre/post objects are byte-identical. The Xeon pre/post objects have identical text, and the two measured conversions retired equal guest instruction counts. On Xeon, Rust finished the wide page 1.124× and 1.129× faster. Both Vive arms retired 311,433 marked instructions per wide conversion, compared with 393,365 for Rust. On the partial-destination tape, the corresponding counts were 19,577 and 24,705. The measured Rust advantage on those two Xeon tapes coexists with fewer Vive instructions.

The [case sources and controls](../../../../cases/core/optimizer/mixed_endian_page/case.toml) and the adjacent compressed file retain the input identities, four-arm correctness receipts, per-block timings and marked counts.

The two Xeon/Rust gaps, `core-page-cursor-wide-page` and `core-page-cursor-partial-dst`, have matched checked-prefix controls. [Issue #237](https://github.com/vive-code-lang/vive/issues/237)
