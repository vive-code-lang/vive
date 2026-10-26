# Final fixed 61-round planner cohort

Finished 2026-10-26 02:00 UTC. Exactly 7,320 rows: 61 repeats x 40
workload/mode cells x three unchanged saved production binaries, 5,000 calls
per batched observation, CPU 95. No additional timing on this ordering leaf.

The raw capture, complete 80-comparison analysis and both interval methods are
included. Earlier seven- and 31-round cohorts remain separate and are not
pooled. First-process-plan measurements remain the prior 31-repeat cohort;
this final cohort measures warm plan construction and drop only.

All eight requested width-16 forward comparisons satisfy the separately
specified one-sided 1.05 upper bound. The maximum is 1.042679 for root,
retained planner, versus short-circuit Rust. Existing two-sided intervals
support seven and leave that comparison unresolved at [0.9953, 1.0636].
Coverage is pointwise, conditional on iid stable repeat-level ratios, and
unadjusted for multiple comparisons. Rotating order does not establish iid.
This is neither a general speedup nor a simultaneous equivalence result.

The complete report retains three secondary slower intervals, one faster
interval, and all unresolved comparisons. No case or outlier was removed.

Collection command:

```
python3 run_planner_matrix.py --binaries planner-inline-binaries \
  --output planner-inline-final61-results.json \
  --iterations 5000 --repeats 61 --cpu 95
```

Analysis command:

```
python3 inline-binding/analyze_paired_uncertainty.py \
  --input planner-inline-final61-results.json --expected-repeats 61 \
  --cohort-label final61-warm-fixed \
  --output inline-binding/paired-uncertainty-final61.json \
  --markdown inline-binding/paired-uncertainty-final61.md
```

The preceding direct-host-inline-compact and direct-host-inline-uncertainty
bundles carry the exact tested patch, generated source, all earlier data and
correctness receipts. This packet supplies the final cohort and refreshed
combined narrative. No executable, object or full assembly is included.
