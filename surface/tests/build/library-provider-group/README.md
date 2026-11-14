# Frozen-provider native groups

Independent packet for #406, frozen before production changes. The new Source
checks successfully against #404's existing three-file Core provider. The reused
UTF-8 Source and canonical module also check successfully against `core/std/utf8.vive`.
Actual check receipts: `/tmp/vive-provider-group-source-probe-406/checks.json`;
these are Source checks, not native group qualification.

Eight word assertions reuse the four old inputs across scalar/Result entries.
Nine UTF-8 assertions reuse earlier meanings with one additive window context;
the original 33+6+33 cohort remains separate. Read [the contract](CONTRACT.md),
[case ledger](CASES.json) and [prospective adoption](ADOPTION.json).

Next: stage the entire ordered entry group through existing #404 authority,
then execute unchanged generated-header consumers and freshness/misuse controls.
No Core source/ABI, code-sharing or performance/token guarantee is introduced.
