# Independent final61 audit

All7,320 rows form the complete40-cell matrix with three variants and61 unique repeats per variant/cell. All80 paired medians, both interval endpoints, one-sided upper bounds, ordered repeat records and target classifications agree with a direct raw-data reconstruction. No7/31 data were pooled.

The one-sided rank38 upper bounds cover at96.39112807% under the stated sampling model. Two-sided ranks23..39 cover at96.03829851%. They remain pointwise, unadjusted and conditional on independence/stability.

| Target | Mode | Control | Median | Two-sided interval | One-sided upper | 1.05 assessment: two-sided / one-sided |
| --- | --- | --- | ---: | --- | ---: | --- |
| child-16-forward | fresh-planner | rust-original | 1.009549 | [0.997100, 1.037279] | 1.035741 | supported / supported |
| child-16-forward | fresh-planner | rust-shortcircuit | 1.016867 | [0.992879, 1.039132] | 1.030924 | supported / supported |
| child-16-forward | retained-planner | rust-original | 1.003234 | [0.988801, 1.018176] | 1.018058 | supported / supported |
| child-16-forward | retained-planner | rust-shortcircuit | 1.011667 | [0.991893, 1.024645] | 1.021250 | supported / supported |
| root-16-forward | fresh-planner | rust-original | 0.997323 | [0.969701, 1.024551] | 1.022292 | supported / supported |
| root-16-forward | fresh-planner | rust-shortcircuit | 1.012498 | [0.976780, 1.036369] | 1.035704 | supported / supported |
| root-16-forward | retained-planner | rust-original | 0.998851 | [0.970059, 1.027667] | 1.025742 | supported / supported |
| root-16-forward | retained-planner | rust-shortcircuit | 1.008577 | [0.995322, 1.063589] | 1.042679 | unresolved / supported |

All requested one-sided upper bounds are below1.05. The unchanged two-sided method leaves root/retained vs short-circuit Rust unresolved because its upper endpoint is1.063589. This difference follows the separately named methods; it must not be hidden by selecting the favorable one.

The following secondary comparisons have two-sided intervals entirely above1 (slower pointwise). The1.05 owner threshold is not adjudicated on these cells:

- child-16-reject-field, retained-planner, vs rust-shortcircuit: median1.011387, interval[1.002553,1.034500].
- child-16-reverse, retained-planner, vs rust-original: median1.020753, interval[1.002207,1.038472].
- root-16-reject-field, fresh-planner, vs rust-shortcircuit: median1.018968, interval[1.003838,1.032502].

One secondary comparison has an interval below1: root-02-reject-field/fresh vs original Rust. Every remaining secondary comparison crosses1; all are retained in final61-audit.csv. No global speed or equivalence claim follows. Shared-host drift, serial dependence and multiple comparisons remain material limitations. Sampling ended at the fixed61 repeats.
