# Capacity-one receiver handoffs

On one eligible physical core, the unified compiler runs the sender on the caller and the receiver on the new pthread. The pre-unification compiler assigns the sender to the pthread. The sender can fill each capacity-one queue before the receiver runs. This reduced the median voluntary and involuntary context switches from five of each to one of each per completed call. All five original and reversed controls created 13 actual threads for 12 warmups and one scored handoff.

| Checked issuer and operand order | Vive / same-provider C, one core | Two eligible cores | Voluntary / involuntary switches per call, one core |
| --- | ---: | ---: | ---: |
| Original d2, sender first | 0.995 | 1.016 | 5 / 5 |
| Before b5df, sender first | 0.997 | 0.984 | 5 / 5 |
| After c601, sender first | 0.554 | 1.002 | 1 / 1 |
| Before b5df, receiver first | 0.551 | 0.995 | 1 / 1 |
| After c601, receiver first | 0.999 | 0.989 | 5 / 5 |

The table uses the 48 matched-provider blocks per placement. The five-arm cohort independently gave before/after median Vive/C wall ratios of 1.002/0.558 on one core and 1.014/1.020 on two. Exchanging the operands in the same checked program reversed the one-core timing and switch counts under each issuer. The provider, handwritten C, C++ and host objects were byte-identical across the selected compiler pair. Their generated Vive objects differed.

The original, pre-unification and post-unification runs each restored all 384 language-only, 192 matched-provider and 1,200 five-arm children. The three runs scored 681,984 completed handoffs. Rust uses synchronous channels and C++ uses futures. The same-provider C comparison isolates the checked caller and its worker placement. Reversing the source operands adds two matched-provider cohorts, each with 192 children.

The ordinary Linux worker ran the three complete seeded schedules on 2026-11-02 UTC. Their start/end windows were original 11:06:27–11:06:37, before 11:06:39–11:06:50, after 11:06:51–11:07:02. Other Lean preparations ran on separate cores during these first windows. The branch exchange and the physical thread checks ran after the serial compiler cohort.

Run the full schedule with `./benchmarks/bench study runtime-handoff -- --core /path/to/core --handoff-cohort every --full-handoff`. For the causal control, select `--handoff-cohort provider --full-handoff --swap-handoff-branches`. The [measurement record](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/benchmarks/results/2026-11-02-history/evidence/research/core-channel-handoff.json.gz) preserves per-cohort counts, paired medians and interquartile ranges, per-arm time and object sizes, and the thread-creation witnesses.
