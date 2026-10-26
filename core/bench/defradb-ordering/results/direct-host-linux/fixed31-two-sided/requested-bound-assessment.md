# Requested median-slowdown bounds

The owner requested a median ratio no greater than 1.05. These assessments use the existing two-sided rank-10/rank-22 intervals at n=31 (97.05506265% conditional coverage), with no simultaneous adjustment.

| Dataset | Cell | Mode | Control | Median | Interval | Assessment |
| --- | --- | --- | --- | ---: | --- | --- |
| warm | child-16-forward | fresh-planner | rust-original | 1.005937 | [0.989669, 1.029828] | conditional bound supported |
| warm | child-16-forward | fresh-planner | rust-shortcircuit | 0.999168 | [0.978093, 1.063690] | unresolved |
| warm | child-16-forward | retained-planner | rust-original | 1.003454 | [0.983783, 1.032347] | conditional bound supported |
| warm | child-16-forward | retained-planner | rust-shortcircuit | 1.006402 | [0.994711, 1.043107] | conditional bound supported |
| warm | root-16-forward | fresh-planner | rust-original | 1.012831 | [0.956514, 1.070915] | unresolved |
| warm | root-16-forward | fresh-planner | rust-shortcircuit | 1.019686 | [0.972082, 1.044205] | conditional bound supported |
| warm | root-16-forward | retained-planner | rust-original | 1.007955 | [0.946083, 1.050481] | unresolved |
| warm | root-16-forward | retained-planner | rust-shortcircuit | 1.016733 | [0.973404, 1.048637] | conditional bound supported |
| first-call | child-16-forward | fresh-planner | rust-original | 1.020861 | [0.986816, 1.041768] | conditional bound supported |
| first-call | child-16-forward | fresh-planner | rust-shortcircuit | 0.994188 | [0.957076, 1.034896] | conditional bound supported |
| first-call | child-16-forward | retained-planner | rust-original | 0.995888 | [0.953867, 1.031312] | conditional bound supported |
| first-call | child-16-forward | retained-planner | rust-shortcircuit | 0.972019 | [0.923926, 0.993754] | conditional bound supported |
| first-call | root-16-forward | fresh-planner | rust-original | 1.013235 | [0.968495, 1.038243] | conditional bound supported |
| first-call | root-16-forward | fresh-planner | rust-shortcircuit | 0.979932 | [0.949032, 1.035068] | conditional bound supported |
| first-call | root-16-forward | retained-planner | rust-original | 0.986810 | [0.952333, 1.036101] | conditional bound supported |
| first-call | root-16-forward | retained-planner | rust-shortcircuit | 0.997907 | [0.962238, 1.049129] | conditional bound supported |

Unresolved warm comparisons: child/fresh against short-circuit Rust; root/fresh against original Rust; root/retained against original Rust. The last upper endpoint is 1.050481, so rounding it to 1.05 must not turn it into support.

No requested comparison is contrary under this interval rule. Every requested first-call comparison supports its pointwise conditional bound. This is not a joint guarantee or a broad Rust-matching result. Shared-host drift and dependence can invalidate the sampling-model coverage; other first-call cells remain at exploratory n=7. Sampling stops at the declared 31 repeats.

Independent arithmetic audit rebuilt all88 warm/first-call comparator cells directly from raw elapsed/iteration records, checked medians and rank endpoints, and checked the central binomial sum independently of the analyzer. All agreed.
