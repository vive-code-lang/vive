# Paired planner median ratios

The estimand is the median of per-repeat Vive/control latency ratios, not the ratio of separate latency medians. Below 1 favors Vive. No cells are pooled into a win.

Each interval is pointwise and unadjusted. Warm results retain all 40 cells. The final first-call cohort contains only the four explicitly declared owner-requested cells.
Other first-call cells remain in the separate exploratory seven-repeat report; they receive no 31-repeat coverage claim.

## planner-inline-final61-results.json

Actual root/child plan construction and drop; fresh mode also clones schemas and constructs/drops Planner. Input Select construction, verification, document fetch and execution excluded from timing.

| Cell | Mode | Focus | Control | n | Median paired ratio | Two-sided interval | Two-sided coverage | One-sided upper | Upper coverage | Owner bound: two-sided / one-sided |
| --- | --- | --- | --- | ---: | ---: | --- | ---: | ---: | ---: | --- |
| child-02-forward | fresh-planner | yes | rust-original | 61 | 1.0090 | [0.9907, 1.0327] | 0.960383 | 1.031353 | 0.963911 |  /  |
| child-02-forward | fresh-planner | yes | rust-shortcircuit | 61 | 1.0066 | [0.9918, 1.0447] | 0.960383 | 1.043777 | 0.963911 |  /  |
| child-02-forward | retained-planner | yes | rust-original | 61 | 1.0044 | [0.9751, 1.0299] | 0.960383 | 1.025971 | 0.963911 |  /  |
| child-02-forward | retained-planner | yes | rust-shortcircuit | 61 | 1.0039 | [0.9828, 1.0310] | 0.960383 | 1.026588 | 0.963911 |  /  |
| child-02-later-candidate | fresh-planner |  | rust-original | 61 | 1.0081 | [0.9831, 1.0281] | 0.960383 | 1.015725 | 0.963911 |  /  |
| child-02-later-candidate | fresh-planner |  | rust-shortcircuit | 61 | 1.0035 | [0.9904, 1.0309] | 0.960383 | 1.025545 | 0.963911 |  /  |
| child-02-later-candidate | retained-planner |  | rust-original | 61 | 0.9976 | [0.9871, 1.0521] | 0.960383 | 1.046280 | 0.963911 |  /  |
| child-02-later-candidate | retained-planner |  | rust-shortcircuit | 61 | 1.0278 | [0.9971, 1.0535] | 0.960383 | 1.049905 | 0.963911 |  /  |
| child-02-reject-direction | fresh-planner |  | rust-original | 61 | 1.0192 | [0.9993, 1.0364] | 0.960383 | 1.033514 | 0.963911 |  /  |
| child-02-reject-direction | fresh-planner |  | rust-shortcircuit | 61 | 1.0125 | [0.9974, 1.0471] | 0.960383 | 1.040858 | 0.963911 |  /  |
| child-02-reject-direction | retained-planner |  | rust-original | 61 | 1.0175 | [0.9863, 1.0466] | 0.960383 | 1.034218 | 0.963911 |  /  |
| child-02-reject-direction | retained-planner |  | rust-shortcircuit | 61 | 1.0199 | [0.9887, 1.0452] | 0.960383 | 1.042474 | 0.963911 |  /  |
| child-02-reject-field | fresh-planner |  | rust-original | 61 | 1.0080 | [0.9723, 1.0303] | 0.960383 | 1.028697 | 0.963911 |  /  |
| child-02-reject-field | fresh-planner |  | rust-shortcircuit | 61 | 1.0092 | [0.9826, 1.0240] | 0.960383 | 1.023409 | 0.963911 |  /  |
| child-02-reject-field | retained-planner |  | rust-original | 61 | 1.0076 | [0.9652, 1.0457] | 0.960383 | 1.040186 | 0.963911 |  /  |
| child-02-reject-field | retained-planner |  | rust-shortcircuit | 61 | 0.9985 | [0.9666, 1.0200] | 0.960383 | 1.010078 | 0.963911 |  /  |
| child-02-reverse | fresh-planner | yes | rust-original | 61 | 1.0048 | [0.9802, 1.0183] | 0.960383 | 1.016569 | 0.963911 |  /  |
| child-02-reverse | fresh-planner | yes | rust-shortcircuit | 61 | 0.9917 | [0.9764, 1.0132] | 0.960383 | 1.012378 | 0.963911 |  /  |
| child-02-reverse | retained-planner | yes | rust-original | 61 | 1.0021 | [0.9769, 1.0353] | 0.960383 | 1.035159 | 0.963911 |  /  |
| child-02-reverse | retained-planner | yes | rust-shortcircuit | 61 | 0.9901 | [0.9662, 1.0124] | 0.960383 | 1.011976 | 0.963911 |  /  |
| child-16-forward | fresh-planner | yes | rust-original | 61 | 1.0095 | [0.9971, 1.0373] | 0.960383 | 1.035741 | 0.963911 | supports_pointwise_conditional_bound / supports_pointwise_conditional_bound |
| child-16-forward | fresh-planner | yes | rust-shortcircuit | 61 | 1.0169 | [0.9929, 1.0391] | 0.960383 | 1.030924 | 0.963911 | supports_pointwise_conditional_bound / supports_pointwise_conditional_bound |
| child-16-forward | retained-planner | yes | rust-original | 61 | 1.0032 | [0.9888, 1.0182] | 0.960383 | 1.018058 | 0.963911 | supports_pointwise_conditional_bound / supports_pointwise_conditional_bound |
| child-16-forward | retained-planner | yes | rust-shortcircuit | 61 | 1.0117 | [0.9919, 1.0246] | 0.960383 | 1.021250 | 0.963911 | supports_pointwise_conditional_bound / supports_pointwise_conditional_bound |
| child-16-later-candidate | fresh-planner |  | rust-original | 61 | 1.0055 | [0.9866, 1.0235] | 0.960383 | 1.022592 | 0.963911 |  /  |
| child-16-later-candidate | fresh-planner |  | rust-shortcircuit | 61 | 1.0085 | [0.9997, 1.0336] | 0.960383 | 1.031060 | 0.963911 |  /  |
| child-16-later-candidate | retained-planner |  | rust-original | 61 | 1.0145 | [0.9995, 1.0361] | 0.960383 | 1.034810 | 0.963911 |  /  |
| child-16-later-candidate | retained-planner |  | rust-shortcircuit | 61 | 1.0063 | [0.9917, 1.0395] | 0.960383 | 1.037873 | 0.963911 |  /  |
| child-16-reject-direction | fresh-planner |  | rust-original | 61 | 1.0131 | [0.9961, 1.0274] | 0.960383 | 1.027030 | 0.963911 |  /  |
| child-16-reject-direction | fresh-planner |  | rust-shortcircuit | 61 | 1.0109 | [0.9911, 1.0356] | 0.960383 | 1.032064 | 0.963911 |  /  |
| child-16-reject-direction | retained-planner |  | rust-original | 61 | 1.0088 | [0.9863, 1.0239] | 0.960383 | 1.023315 | 0.963911 |  /  |
| child-16-reject-direction | retained-planner |  | rust-shortcircuit | 61 | 1.0094 | [0.9865, 1.0253] | 0.960383 | 1.023723 | 0.963911 |  /  |
| child-16-reject-field | fresh-planner |  | rust-original | 61 | 1.0065 | [0.9937, 1.0210] | 0.960383 | 1.019300 | 0.963911 |  /  |
| child-16-reject-field | fresh-planner |  | rust-shortcircuit | 61 | 1.0068 | [0.9937, 1.0278] | 0.960383 | 1.024932 | 0.963911 |  /  |
| child-16-reject-field | retained-planner |  | rust-original | 61 | 1.0013 | [0.9889, 1.0216] | 0.960383 | 1.021520 | 0.963911 |  /  |
| child-16-reject-field | retained-planner |  | rust-shortcircuit | 61 | 1.0114 | [1.0026, 1.0345] | 0.960383 | 1.032210 | 0.963911 |  /  |
| child-16-reverse | fresh-planner | yes | rust-original | 61 | 1.0135 | [0.9974, 1.0354] | 0.960383 | 1.034689 | 0.963911 |  /  |
| child-16-reverse | fresh-planner | yes | rust-shortcircuit | 61 | 1.0149 | [0.9965, 1.0286] | 0.960383 | 1.027463 | 0.963911 |  /  |
| child-16-reverse | retained-planner | yes | rust-original | 61 | 1.0208 | [1.0022, 1.0385] | 0.960383 | 1.037621 | 0.963911 |  /  |
| child-16-reverse | retained-planner | yes | rust-shortcircuit | 61 | 1.0126 | [0.9926, 1.0374] | 0.960383 | 1.034408 | 0.963911 |  /  |
| root-02-forward | fresh-planner | yes | rust-original | 61 | 1.0002 | [0.9833, 1.0398] | 0.960383 | 1.033033 | 0.963911 |  /  |
| root-02-forward | fresh-planner | yes | rust-shortcircuit | 61 | 1.0201 | [0.9715, 1.0575] | 0.960383 | 1.056855 | 0.963911 |  /  |
| root-02-forward | retained-planner | yes | rust-original | 61 | 0.9948 | [0.9759, 1.0234] | 0.960383 | 1.018598 | 0.963911 |  /  |
| root-02-forward | retained-planner | yes | rust-shortcircuit | 61 | 1.0242 | [0.9963, 1.0521] | 0.960383 | 1.050208 | 0.963911 |  /  |
| root-02-later-candidate | fresh-planner |  | rust-original | 61 | 0.9965 | [0.9779, 1.0181] | 0.960383 | 1.017944 | 0.963911 |  /  |
| root-02-later-candidate | fresh-planner |  | rust-shortcircuit | 61 | 1.0053 | [0.9794, 1.0298] | 0.960383 | 1.029068 | 0.963911 |  /  |
| root-02-later-candidate | retained-planner |  | rust-original | 61 | 0.9718 | [0.9517, 1.0087] | 0.960383 | 1.000551 | 0.963911 |  /  |
| root-02-later-candidate | retained-planner |  | rust-shortcircuit | 61 | 1.0020 | [0.9567, 1.0363] | 0.960383 | 1.029936 | 0.963911 |  /  |
| root-02-reject-direction | fresh-planner |  | rust-original | 61 | 0.9902 | [0.9671, 1.0167] | 0.960383 | 1.013155 | 0.963911 |  /  |
| root-02-reject-direction | fresh-planner |  | rust-shortcircuit | 61 | 1.0077 | [0.9910, 1.0428] | 0.960383 | 1.038010 | 0.963911 |  /  |
| root-02-reject-direction | retained-planner |  | rust-original | 61 | 0.9874 | [0.9523, 1.0110] | 0.960383 | 1.009503 | 0.963911 |  /  |
| root-02-reject-direction | retained-planner |  | rust-shortcircuit | 61 | 1.0104 | [0.9899, 1.0457] | 0.960383 | 1.045086 | 0.963911 |  /  |
| root-02-reject-field | fresh-planner |  | rust-original | 61 | 0.9762 | [0.9431, 0.9982] | 0.960383 | 0.997161 | 0.963911 |  /  |
| root-02-reject-field | fresh-planner |  | rust-shortcircuit | 61 | 0.9983 | [0.9700, 1.0082] | 0.960383 | 1.007814 | 0.963911 |  /  |
| root-02-reject-field | retained-planner |  | rust-original | 61 | 0.9947 | [0.9534, 1.0311] | 0.960383 | 1.029010 | 0.963911 |  /  |
| root-02-reject-field | retained-planner |  | rust-shortcircuit | 61 | 1.0083 | [0.9960, 1.0248] | 0.960383 | 1.020523 | 0.963911 |  /  |
| root-02-reverse | fresh-planner | yes | rust-original | 61 | 1.0034 | [0.9810, 1.0370] | 0.960383 | 1.035109 | 0.963911 |  /  |
| root-02-reverse | fresh-planner | yes | rust-shortcircuit | 61 | 1.0128 | [0.9880, 1.0377] | 0.960383 | 1.033536 | 0.963911 |  /  |
| root-02-reverse | retained-planner | yes | rust-original | 61 | 0.9994 | [0.9679, 1.0261] | 0.960383 | 1.019279 | 0.963911 |  /  |
| root-02-reverse | retained-planner | yes | rust-shortcircuit | 61 | 0.9958 | [0.9727, 1.0165] | 0.960383 | 1.015845 | 0.963911 |  /  |
| root-16-forward | fresh-planner | yes | rust-original | 61 | 0.9973 | [0.9697, 1.0246] | 0.960383 | 1.022292 | 0.963911 | supports_pointwise_conditional_bound / supports_pointwise_conditional_bound |
| root-16-forward | fresh-planner | yes | rust-shortcircuit | 61 | 1.0125 | [0.9768, 1.0364] | 0.960383 | 1.035704 | 0.963911 | supports_pointwise_conditional_bound / supports_pointwise_conditional_bound |
| root-16-forward | retained-planner | yes | rust-original | 61 | 0.9989 | [0.9701, 1.0277] | 0.960383 | 1.025742 | 0.963911 | supports_pointwise_conditional_bound / supports_pointwise_conditional_bound |
| root-16-forward | retained-planner | yes | rust-shortcircuit | 61 | 1.0086 | [0.9953, 1.0636] | 0.960383 | 1.042679 | 0.963911 | unresolved / supports_pointwise_conditional_bound |
| root-16-later-candidate | fresh-planner |  | rust-original | 61 | 1.0122 | [0.9906, 1.0212] | 0.960383 | 1.015960 | 0.963911 |  /  |
| root-16-later-candidate | fresh-planner |  | rust-shortcircuit | 61 | 1.0105 | [0.9789, 1.0309] | 0.960383 | 1.027243 | 0.963911 |  /  |
| root-16-later-candidate | retained-planner |  | rust-original | 61 | 0.9752 | [0.9558, 1.0143] | 0.960383 | 1.010360 | 0.963911 |  /  |
| root-16-later-candidate | retained-planner |  | rust-shortcircuit | 61 | 0.9950 | [0.9578, 1.0388] | 0.960383 | 1.035785 | 0.963911 |  /  |
| root-16-reject-direction | fresh-planner |  | rust-original | 61 | 0.9959 | [0.9692, 1.0160] | 0.960383 | 1.015287 | 0.963911 |  /  |
| root-16-reject-direction | fresh-planner |  | rust-shortcircuit | 61 | 0.9892 | [0.9731, 1.0129] | 0.960383 | 1.012706 | 0.963911 |  /  |
| root-16-reject-direction | retained-planner |  | rust-original | 61 | 0.9887 | [0.9642, 1.0197] | 0.960383 | 1.019352 | 0.963911 |  /  |
| root-16-reject-direction | retained-planner |  | rust-shortcircuit | 61 | 1.0051 | [0.9827, 1.0191] | 0.960383 | 1.017654 | 0.963911 |  /  |
| root-16-reject-field | fresh-planner |  | rust-original | 61 | 1.0094 | [0.9768, 1.0220] | 0.960383 | 1.020990 | 0.963911 |  /  |
| root-16-reject-field | fresh-planner |  | rust-shortcircuit | 61 | 1.0190 | [1.0038, 1.0325] | 0.960383 | 1.030178 | 0.963911 |  /  |
| root-16-reject-field | retained-planner |  | rust-original | 61 | 0.9958 | [0.9681, 1.0162] | 0.960383 | 1.012655 | 0.963911 |  /  |
| root-16-reject-field | retained-planner |  | rust-shortcircuit | 61 | 0.9957 | [0.9788, 1.0195] | 0.960383 | 1.015811 | 0.963911 |  /  |
| root-16-reverse | fresh-planner | yes | rust-original | 61 | 0.9867 | [0.9629, 1.0088] | 0.960383 | 0.999911 | 0.963911 |  /  |
| root-16-reverse | fresh-planner | yes | rust-shortcircuit | 61 | 1.0133 | [0.9856, 1.0270] | 0.960383 | 1.025607 | 0.963911 |  /  |
| root-16-reverse | retained-planner | yes | rust-original | 61 | 0.9967 | [0.9689, 1.0247] | 0.960383 | 1.023762 | 0.963911 |  /  |
| root-16-reverse | retained-planner | yes | rust-shortcircuit | 61 | 0.9963 | [0.9751, 1.0224] | 0.960383 | 1.020984 | 0.963911 |  /  |

## Assumptions and limits

- Intervals are pointwise and unadjusted: warm has40 cells x2 controls; selected final first-call data has4 cells x2 controls. The original16 focus cells and owner4 targets are still multiple comparisons. These intervals do not provide simultaneous95% coverage or authorize selecting a global winner.
- The binomial coverage guarantee assumes independent identically distributed repeat-level paired ratios with a stable population median. For a continuous distribution the stated coverage is exact; ties make it conservative under that model.
- Pairing uses the same repeat/workload/mode; variants execute sequentially. Rotation reduces some order imbalance but is not randomization and does not establish independence or stationarity.
- Shared-host contention, thermal/frequency changes, allocator state, serial drift and dependence can invalidate nominal coverage. Pairing cannot remove systematic differences that act differently on the variants.
- Ordered per-repeat ratios and component timings are retained to inspect drift. No effective sample size, causal correction, log-normal model or outlier exclusion is inferred. Only the explicitly owner-requested 1.05 slowdown bound is assessed on its four named target cells per dataset; it is not equivalence or broad Rust matching.
- A batched repeat is one observation even when it contains 5,000 calls. Repeated calls within a batch do not increase n. First-call and warm datasets have different drop/setup boundaries and remain separate.
- No log-mean interval is supplied: it would add distributional/independence assumptions without evidence that they hold here.
