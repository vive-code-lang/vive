> Historical report. Some interpretations are superseded. Read the [corrections and evidence limits](../../../CORRECTIONS.md) before using this record. This is not a final design recommendation.

# R3: output commit, i.e. forwarding a public result pointer (observed)

Expected answers: `EXPECTED.txt` (written first). Raw: `raw/run.log`; asm `raw/commit.{clang,gcc}.O2.s`. 4/4 MATCH.

| worker | wrapper | 1+2 | UINT64_MAX+1 (refusal) |
|---|---|---|---|
| writes output only after success (`w_late`) | staged | ok=1 result=3 | ok=0 result=57005 (untouched) |
| `w_late` | forwarded | ok=1 result=3 | ok=0 result=57005 (untouched) |
| writes wrapped sum, then refuses (`w_early`) | staged | ok=1 result=3 | ok=0 result=57005 (untouched) |
| `w_early` | forwarded | ok=1 result=3 | ok=0 **result=0** (export contract violated) |

`add_carried` (`{bool ok; uint64_t value}`) at -O2: clang `addq; cmovaeq → %rdx; setae %al; retq`, gcc `%eax`/`%rdx`.
There is no store through a hidden pointer on x86-64 SysV. E4 showed the same 16-byte class goes to memory on
wasm32 (clang), so this is per-target.

## Interpretation
- Forwarding legality is a property of the worker's **refusal-path write footprint** (plus alias facts, E3 C5'), not
  of the types or the success values. Core may legitimately expose a written prefix on refusal
  (`docs/research/optimization-policy.md:45`). The export contract separately keeps the result untouched
  (`surface/CORE_INTERFACE.md:55`), so the wrapper must stage unless that footprint is proved empty. This is the
  predicate in issue #205's "Next action". It is not evidence about #205's current measured gap.
- A direct `uint64_t add(uint64_t,uint64_t)` is a complete lowering only for a total contract (`add_wrapping`). For a
  checked add, the refusal must travel somewhere, for example a status plus out-pointer or a two-register carrier.
