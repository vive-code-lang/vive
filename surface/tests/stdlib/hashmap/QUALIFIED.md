# Checked word hash-map subset

S-LIBRARY-032, paired D327/C339. Five new independent histories; no reused case objects.

| Material | Revision |
| --- | --- |
| Frozen packet | `1a3f59c901d25fc9c8a9a4e61b44c7f5eb7fa062` |
| Implementation | `9bf03bec0565e6fde50030bca6eec42bfd172a10` |
| Library adoption | `9bf03bec0565e6fde50030bca6eec42bfd172a10` |
| Runtime source | `229735de13b5dcb0194aa1014867fcfac2ab1e16` |
| Compiler tools | `9bf03bec0565e6fde50030bca6eec42bfd172a10` |

## Actual qualification

Continued five-tool build exits 0 in 124.562 seconds; the first build remains a separate -9 timeout after 360.650 seconds, not a successful build. All 66 focused methods exit 0 (39.946 unittest / 41.013 supervised seconds). Runtime and supervisor exit 0 in 58.938 seconds: 18 commands, 10 Reference and 20 native observations, two maps and four retired ELF hosts. Five new independent histories cover insertion/duplicate flags, length/capacity, scalar input snapshots and initial/growth allocation refusal, including null frees, through both call modes and native O0/O2 only. No sanitizer or stored-payload lookup observation is claimed. Original Source key-family refusal and direct 3/2 versus wire 0/0 requirement-loss receipts remain. Concrete word property checks and strict residual requirement decoding remain trusted implementation boundaries, not a general key-family or end-to-end theorem. Latest successful full remains 3108; the later 3133 failed attempt and separate 16-method correction retain their own pins.

| Gate | Actual exit | Scope |
| --- | --- | --- |
| baseline | 0 | {'provider_Core': 0, 'provider_snapshot': 0, 'Source_expected_refusal': 2, 'direct_insert_requirements': 3, 'direct_drop_requirements': 2, 'old_wire_requirements': 0} |
| first build timeout | -9 | {'timeout_or_interrupt': True, 'seconds': 360.65043477201834} |
| continued build | 0 | {'seconds': 124.5619425639743} |
| focused | 0 | {'methods': 66, 'unittest_seconds': 39.946, 'seconds': 41.013373041991144} |
| runtime O0 O2 | 0 | {'seconds': 58.93788844998926, 'sanitizers': False, 'commands': 18, 'Reference': 10, 'native': 20, 'maps': 2, 'ELFs': 4} |

## Preserved boundary and limits

The original key-family refusal and executed direct-versus-wire baseline are
retained: map_insert has three requirements and map_drop two in the direct
catalog, while the old wire path lost both sets. Correcting transport must retain
residual conditional/method/nominal/fault obligations, not ignore them to admit
this module. Actual word-property checks and strict per-entry wire decoding
remain trusted implementation steps; optional explanation defaults are not an
exact source-origin claim.

[CASES.json](CASES.json) freezes five independent input/output and allocator/free
histories before execution, including null frees and separate initial/growth
refusal. It observes insertion/duplicate flags, length, capacity and unchanged
Source scalar arguments. No lookup means resident duplicate payload preservation
is not observed by this cohort. No collision/iteration/generic-key/exhaustion,
performance/size/token, database-parity or end-to-end/native theorem claim.

Receipts: `.research-cache/evidence/std-hashmap-linux-20261118-local`.

All four owned ELF hosts retired: 106496 allocated bytes (93696 logical bytes) recovered. No Cargo output was created by this cohort; retain the active Lean compiler cache.
