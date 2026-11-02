# Whole compiler cost of the default HashMap policy

Every number below is the median of two complete compiler processes on a Xeon Platinum 8573C. The inline form adds 17 unused procedures to the imported source. Moving them to a separate module returns the import closure to 88 procedures.

| Core issuer | Original | Inline | Separate |
|---|---:|---:|---:|
| historical | 75.20 M Ir | 91.40 M Ir | 75.19 M Ir |
| before | 75.07 M Ir | 89.17 M Ir | 75.06 M Ir |
| after | 100.42 M Ir | 118.80 M Ir | 100.43 M Ir |

The post-unification default export used 33.8% more guest instructions than the pre-unification export. The empty-map reference control rose from 70.17 M to 91.86 M while returning 7 on both compilers. Its increase is 85% of the increase measured on the export path. Both paths load and check the same five files. The post-unification profile attributes 69.6 M inclusive instructions to `Vive.Compiler.load` and 52.5 M of those to `Vive.Compiler.check`.

The three historical reissues match the original 13,765-byte C units and 3,392-byte ELF objects byte for byte. The post-unification C units are 13,768 bytes. All three post-unification objects match the pre-unification objects. The normal three-process selection took 11.07 s on one physical core, and selecting one form runs one process. [Raw export and reference observations](core-family-policy-exports.json.gz) · [Run the study](../../../../studies/core/family_policy_exports/README.md) · [Single-root source admission cost](https://github.com/vive-code-lang/vive/issues/267)
