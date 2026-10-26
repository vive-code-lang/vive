# Paired planner median ratios

The estimand is the median of per-repeat Vive/control latency ratios, not the ratio of separate latency medians. Below 1 favors Vive. No cells are pooled into a win.

Each interval is pointwise and unadjusted. Warm results retain all 40 cells. The final first-call cohort contains only the four explicitly declared owner-requested cells.
Other first-call cells remain in the separate exploratory seven-repeat report; they receive no 31-repeat coverage claim.

## planner-inline-extended-results.json

Actual root/child plan construction and drop; fresh mode also clones schemas and constructs/drops Planner. Input Select construction, verification, document fetch and execution excluded from timing.

| Cell | Mode | Focus | Control | n | Median paired ratio | Exact-rank interval | Conditional coverage | Owner 1.05 bound |
| --- | --- | --- | --- | ---: | ---: | --- | ---: | --- |
| child-02-forward | fresh-planner | yes | rust-original | 31 | 0.9794 | [0.9498, 1.0056] | 0.970551 |  |
| child-02-forward | fresh-planner | yes | rust-shortcircuit | 31 | 0.9969 | [0.9666, 1.0303] | 0.970551 |  |
| child-02-forward | retained-planner | yes | rust-original | 31 | 0.9907 | [0.9612, 1.0220] | 0.970551 |  |
| child-02-forward | retained-planner | yes | rust-shortcircuit | 31 | 1.0038 | [0.9878, 1.0527] | 0.970551 |  |
| child-02-later-candidate | fresh-planner |  | rust-original | 31 | 0.9919 | [0.9588, 1.0248] | 0.970551 |  |
| child-02-later-candidate | fresh-planner |  | rust-shortcircuit | 31 | 1.0096 | [0.9911, 1.0281] | 0.970551 |  |
| child-02-later-candidate | retained-planner |  | rust-original | 31 | 1.0149 | [0.9845, 1.0418] | 0.970551 |  |
| child-02-later-candidate | retained-planner |  | rust-shortcircuit | 31 | 1.0110 | [0.9825, 1.0405] | 0.970551 |  |
| child-02-reject-direction | fresh-planner |  | rust-original | 31 | 0.9863 | [0.9613, 1.0024] | 0.970551 |  |
| child-02-reject-direction | fresh-planner |  | rust-shortcircuit | 31 | 0.9991 | [0.9790, 1.0275] | 0.970551 |  |
| child-02-reject-direction | retained-planner |  | rust-original | 31 | 0.9853 | [0.9528, 1.0160] | 0.970551 |  |
| child-02-reject-direction | retained-planner |  | rust-shortcircuit | 31 | 0.9914 | [0.9598, 1.0263] | 0.970551 |  |
| child-02-reject-field | fresh-planner |  | rust-original | 31 | 1.0000 | [0.9374, 1.0418] | 0.970551 |  |
| child-02-reject-field | fresh-planner |  | rust-shortcircuit | 31 | 1.0118 | [0.9824, 1.0432] | 0.970551 |  |
| child-02-reject-field | retained-planner |  | rust-original | 31 | 0.9589 | [0.9303, 0.9942] | 0.970551 |  |
| child-02-reject-field | retained-planner |  | rust-shortcircuit | 31 | 0.9964 | [0.9691, 1.0189] | 0.970551 |  |
| child-02-reverse | fresh-planner | yes | rust-original | 31 | 0.9750 | [0.9437, 1.0103] | 0.970551 |  |
| child-02-reverse | fresh-planner | yes | rust-shortcircuit | 31 | 0.9975 | [0.9762, 1.0356] | 0.970551 |  |
| child-02-reverse | retained-planner | yes | rust-original | 31 | 0.9518 | [0.9321, 1.0126] | 0.970551 |  |
| child-02-reverse | retained-planner | yes | rust-shortcircuit | 31 | 0.9834 | [0.9534, 1.0248] | 0.970551 |  |
| child-16-forward | fresh-planner | yes | rust-original | 31 | 1.0059 | [0.9897, 1.0298] | 0.970551 | supports_pointwise_conditional_bound |
| child-16-forward | fresh-planner | yes | rust-shortcircuit | 31 | 0.9992 | [0.9781, 1.0637] | 0.970551 | unresolved |
| child-16-forward | retained-planner | yes | rust-original | 31 | 1.0035 | [0.9838, 1.0323] | 0.970551 | supports_pointwise_conditional_bound |
| child-16-forward | retained-planner | yes | rust-shortcircuit | 31 | 1.0064 | [0.9947, 1.0431] | 0.970551 | supports_pointwise_conditional_bound |
| child-16-later-candidate | fresh-planner |  | rust-original | 31 | 1.0011 | [0.9742, 1.0220] | 0.970551 |  |
| child-16-later-candidate | fresh-planner |  | rust-shortcircuit | 31 | 1.0033 | [0.9923, 1.0246] | 0.970551 |  |
| child-16-later-candidate | retained-planner |  | rust-original | 31 | 0.9946 | [0.9688, 1.0105] | 0.970551 |  |
| child-16-later-candidate | retained-planner |  | rust-shortcircuit | 31 | 0.9984 | [0.9824, 1.0272] | 0.970551 |  |
| child-16-reject-direction | fresh-planner |  | rust-original | 31 | 0.9856 | [0.9595, 1.0027] | 0.970551 |  |
| child-16-reject-direction | fresh-planner |  | rust-shortcircuit | 31 | 0.9980 | [0.9735, 1.0237] | 0.970551 |  |
| child-16-reject-direction | retained-planner |  | rust-original | 31 | 0.9885 | [0.9638, 1.0179] | 0.970551 |  |
| child-16-reject-direction | retained-planner |  | rust-shortcircuit | 31 | 1.0098 | [1.0012, 1.0359] | 0.970551 |  |
| child-16-reject-field | fresh-planner |  | rust-original | 31 | 1.0006 | [0.9780, 1.0308] | 0.970551 |  |
| child-16-reject-field | fresh-planner |  | rust-shortcircuit | 31 | 0.9949 | [0.9787, 1.0340] | 0.970551 |  |
| child-16-reject-field | retained-planner |  | rust-original | 31 | 0.9891 | [0.9763, 1.0118] | 0.970551 |  |
| child-16-reject-field | retained-planner |  | rust-shortcircuit | 31 | 1.0076 | [0.9860, 1.0212] | 0.970551 |  |
| child-16-reverse | fresh-planner | yes | rust-original | 31 | 1.0249 | [0.9850, 1.0566] | 0.970551 |  |
| child-16-reverse | fresh-planner | yes | rust-shortcircuit | 31 | 1.0236 | [0.9866, 1.0485] | 0.970551 |  |
| child-16-reverse | retained-planner | yes | rust-original | 31 | 1.0107 | [0.9704, 1.0385] | 0.970551 |  |
| child-16-reverse | retained-planner | yes | rust-shortcircuit | 31 | 1.0184 | [0.9854, 1.0474] | 0.970551 |  |
| root-02-forward | fresh-planner | yes | rust-original | 31 | 1.0056 | [0.9895, 1.0533] | 0.970551 |  |
| root-02-forward | fresh-planner | yes | rust-shortcircuit | 31 | 0.9880 | [0.9500, 1.0269] | 0.970551 |  |
| root-02-forward | retained-planner | yes | rust-original | 31 | 0.9882 | [0.8983, 1.0886] | 0.970551 |  |
| root-02-forward | retained-planner | yes | rust-shortcircuit | 31 | 0.9892 | [0.9793, 1.0585] | 0.970551 |  |
| root-02-later-candidate | fresh-planner |  | rust-original | 31 | 1.0103 | [0.9818, 1.0391] | 0.970551 |  |
| root-02-later-candidate | fresh-planner |  | rust-shortcircuit | 31 | 0.9920 | [0.9396, 1.0517] | 0.970551 |  |
| root-02-later-candidate | retained-planner |  | rust-original | 31 | 0.9793 | [0.9121, 1.0910] | 0.970551 |  |
| root-02-later-candidate | retained-planner |  | rust-shortcircuit | 31 | 0.9816 | [0.9579, 1.0367] | 0.970551 |  |
| root-02-reject-direction | fresh-planner |  | rust-original | 31 | 0.9982 | [0.9341, 1.0408] | 0.970551 |  |
| root-02-reject-direction | fresh-planner |  | rust-shortcircuit | 31 | 0.9913 | [0.9226, 1.0124] | 0.970551 |  |
| root-02-reject-direction | retained-planner |  | rust-original | 31 | 0.9795 | [0.9274, 1.0533] | 0.970551 |  |
| root-02-reject-direction | retained-planner |  | rust-shortcircuit | 31 | 1.0147 | [0.9472, 1.1210] | 0.970551 |  |
| root-02-reject-field | fresh-planner |  | rust-original | 31 | 0.9860 | [0.9305, 1.0316] | 0.970551 |  |
| root-02-reject-field | fresh-planner |  | rust-shortcircuit | 31 | 1.0005 | [0.9609, 1.0818] | 0.970551 |  |
| root-02-reject-field | retained-planner |  | rust-original | 31 | 0.9651 | [0.9196, 1.0064] | 0.970551 |  |
| root-02-reject-field | retained-planner |  | rust-shortcircuit | 31 | 1.0117 | [0.9779, 1.0581] | 0.970551 |  |
| root-02-reverse | fresh-planner | yes | rust-original | 31 | 0.9890 | [0.9276, 1.0541] | 0.970551 |  |
| root-02-reverse | fresh-planner | yes | rust-shortcircuit | 31 | 1.0004 | [0.9709, 1.0553] | 0.970551 |  |
| root-02-reverse | retained-planner | yes | rust-original | 31 | 0.9944 | [0.9598, 1.0065] | 0.970551 |  |
| root-02-reverse | retained-planner | yes | rust-shortcircuit | 31 | 0.9838 | [0.8826, 1.0350] | 0.970551 |  |
| root-16-forward | fresh-planner | yes | rust-original | 31 | 1.0128 | [0.9565, 1.0709] | 0.970551 | unresolved |
| root-16-forward | fresh-planner | yes | rust-shortcircuit | 31 | 1.0197 | [0.9721, 1.0442] | 0.970551 | supports_pointwise_conditional_bound |
| root-16-forward | retained-planner | yes | rust-original | 31 | 1.0080 | [0.9461, 1.0505] | 0.970551 | unresolved |
| root-16-forward | retained-planner | yes | rust-shortcircuit | 31 | 1.0167 | [0.9734, 1.0486] | 0.970551 | supports_pointwise_conditional_bound |
| root-16-later-candidate | fresh-planner |  | rust-original | 31 | 0.9998 | [0.9367, 1.0309] | 0.970551 |  |
| root-16-later-candidate | fresh-planner |  | rust-shortcircuit | 31 | 1.0164 | [0.9941, 1.0371] | 0.970551 |  |
| root-16-later-candidate | retained-planner |  | rust-original | 31 | 0.9860 | [0.9347, 1.0233] | 0.970551 |  |
| root-16-later-candidate | retained-planner |  | rust-shortcircuit | 31 | 1.0130 | [0.9562, 1.0588] | 0.970551 |  |
| root-16-reject-direction | fresh-planner |  | rust-original | 31 | 0.9966 | [0.9548, 1.0314] | 0.970551 |  |
| root-16-reject-direction | fresh-planner |  | rust-shortcircuit | 31 | 1.0079 | [0.9757, 1.0480] | 0.970551 |  |
| root-16-reject-direction | retained-planner |  | rust-original | 31 | 0.9841 | [0.9461, 1.0336] | 0.970551 |  |
| root-16-reject-direction | retained-planner |  | rust-shortcircuit | 31 | 1.0058 | [0.9750, 1.0212] | 0.970551 |  |
| root-16-reject-field | fresh-planner |  | rust-original | 31 | 0.9853 | [0.9587, 1.0174] | 0.970551 |  |
| root-16-reject-field | fresh-planner |  | rust-shortcircuit | 31 | 0.9972 | [0.9655, 1.0251] | 0.970551 |  |
| root-16-reject-field | retained-planner |  | rust-original | 31 | 0.9951 | [0.9501, 1.0410] | 0.970551 |  |
| root-16-reject-field | retained-planner |  | rust-shortcircuit | 31 | 1.0006 | [0.9808, 1.0393] | 0.970551 |  |
| root-16-reverse | fresh-planner | yes | rust-original | 31 | 0.9786 | [0.9436, 1.0153] | 0.970551 |  |
| root-16-reverse | fresh-planner | yes | rust-shortcircuit | 31 | 1.0091 | [0.9857, 1.0386] | 0.970551 |  |
| root-16-reverse | retained-planner | yes | rust-original | 31 | 0.9867 | [0.9630, 1.0326] | 0.970551 |  |
| root-16-reverse | retained-planner | yes | rust-shortcircuit | 31 | 1.0129 | [0.9759, 1.0348] | 0.970551 |  |

## planner-inline-extended-first-results.json

Shared-host process-first-plan samples for root-16-forward and child-16-forward in retained/fresh modes, after input/schema fixture construction. Each process plans exactly one selected workload/mode before verification or warmup. Retained mode excludes Planner construction; fresh mode includes schema clone and Planner construction/drop. Both exclude plan-result drop, verification, execution, and process startup. No database/storage timing claim.

| Cell | Mode | Focus | Control | n | Median paired ratio | Exact-rank interval | Conditional coverage | Owner 1.05 bound |
| --- | --- | --- | --- | ---: | ---: | --- | ---: | --- |
| child-16-forward | fresh-planner | yes | rust-original | 31 | 1.0209 | [0.9868, 1.0418] | 0.970551 | supports_pointwise_conditional_bound |
| child-16-forward | fresh-planner | yes | rust-shortcircuit | 31 | 0.9942 | [0.9571, 1.0349] | 0.970551 | supports_pointwise_conditional_bound |
| child-16-forward | retained-planner | yes | rust-original | 31 | 0.9959 | [0.9539, 1.0313] | 0.970551 | supports_pointwise_conditional_bound |
| child-16-forward | retained-planner | yes | rust-shortcircuit | 31 | 0.9720 | [0.9239, 0.9938] | 0.970551 | supports_pointwise_conditional_bound |
| root-16-forward | fresh-planner | yes | rust-original | 31 | 1.0132 | [0.9685, 1.0382] | 0.970551 | supports_pointwise_conditional_bound |
| root-16-forward | fresh-planner | yes | rust-shortcircuit | 31 | 0.9799 | [0.9490, 1.0351] | 0.970551 | supports_pointwise_conditional_bound |
| root-16-forward | retained-planner | yes | rust-original | 31 | 0.9868 | [0.9523, 1.0361] | 0.970551 | supports_pointwise_conditional_bound |
| root-16-forward | retained-planner | yes | rust-shortcircuit | 31 | 0.9979 | [0.9622, 1.0491] | 0.970551 | supports_pointwise_conditional_bound |

## Assumptions and limits

- Intervals are pointwise and unadjusted: warm has40 cells x2 controls; selected final first-call data has4 cells x2 controls. The original16 focus cells and owner4 targets are still multiple comparisons. These intervals do not provide simultaneous95% coverage or authorize selecting a global winner.
- The binomial coverage guarantee assumes independent identically distributed repeat-level paired ratios with a stable population median. For a continuous distribution the stated coverage is exact; ties make it conservative under that model.
- Pairing uses the same repeat/workload/mode; variants execute sequentially. Rotation reduces some order imbalance but is not randomization and does not establish independence or stationarity.
- Shared-host contention, thermal/frequency changes, allocator state, serial drift and dependence can invalidate nominal coverage. Pairing cannot remove systematic differences that act differently on the variants.
- Ordered per-repeat ratios and component timings are retained to inspect drift. No effective sample size, causal correction, log-normal model or outlier exclusion is inferred. Only the explicitly owner-requested 1.05 slowdown bound is assessed on its four named target cells per dataset; it is not equivalence or broad Rust matching.
- A batched repeat is one observation even when it contains 5,000 calls. Repeated calls within a batch do not increase n. First-call and warm datasets have different drop/setup boundaries and remain separate.
- No log-mean interval is supplied: it would add distributional/independence assumptions without evidence that they hold here.
