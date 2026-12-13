# Checked numeric shifts

The [program](candidate.vive) shifts 64-bit words. It traps for a
count of 64, a left shift that loses a high bit, or a result outside
the selected domain. For narrower integers, the count limit is the
bit width of the left operand.
Run the [word tests](../full-word/README.md) for the current replay.

## Earlier qualification

Scalar-0 admits `<<` and `>>` with checked counts and results. The result keeps
the data's nominal domain. Runtime counts use their own numeric domain;
direct literal counts are an internal operand role, with no public numeric default.

Data evaluates before count, exactly once each. Counts of 64 or more trap after
both operands. Left shifts reject lost high bits before checking the result's
nominal bounds; right shifts compute unsigned floor division by a power of two.
Actual operation constants retain their values even outside the contextual data
domain. Earlier failures cannot be repaired by later shifts.

Both-constant invalid operations reject `S_CONSTANT`. Dynamic data shifted by
literal 64 remains admitted and traps after its effects. Unanchored `n << (1+2)`
remains `S_INFERENCE`; declare `Count` and write `n << Count(1+2)`, or use an
expression anchored by a typed count. Prefix, logical short circuiting and
contextual count/Bytes separators retain their earlier behavior.

The [contract](CONTRACT.md), [Source](candidate.vive), [handwritten Core](direct-core.vive)
and [manual packet](CASES.json) precede implementation. Original numeric and
host/capture histories, Source-only controls and the [separate public tool checks](public_tools.py)
are counted separately. The prior bitwise deferred-shift fixture is explicitly
adopted as positive; its original JSON forecast remains unchanged, as does the
complement refusal.

## Finite qualification

Independent Source `b8e308f60` and manual packet `9182ab689` precede the
implementation; Source harness/adoption is frozen at `101c0fcc3`.

| Phase | Numeric Reference | Host Reference | Numeric native | Host safe/raw, each |
| --- | ---: | ---: | ---: | ---: |
| Authored Core | 24 | 6 | 48 | 12 |
| Surface, both requested lowering styles | 48 | 12 | 96 | 24 |

Native runs use O0/O3: 90 total Reference, 144 numeric native and 36 host
observations per route, with 22 clients and 102 object compilations. Six prior
no-shift Core/API byte pairs remain exact. Public C output-pointer activity and
Rust by-value inactive carriers remain separate. No runtime, harness, Source or
manual-answer repairs were needed.

Eight new Source methods pass. The focused numeric suite passes 50 methods in
both Python modes; 77 unit methods pass normally. Four separate actual CLI
Reference executions and four API/context calls pass, checking exact large
integer JSON and absence of a public literal-count type/default. Those actors
are excluded from the table. Count/Bytes endpoint controls remain Source-only.
Both generated specs pass draft 131 / contract 142 with 20 VC contracts,
42 recovered features, 24 resource profiles, 807 reviewed paths and 15 examples.

Exact producers/reports/working patch and separate public tool receipts are
retained in the [verified two-asset release](EVIDENCE-20261112.md). The runtime guard retains input HEAD
`101c0fcc3` and exact dirty production files, not an uncommitted-code theorem.
All 124 owned outputs retired 67,860,128 logical bytes after consumers; allocated
blocks were not measured. No Cargo/new Core build; shared active Core cache stays.

 Existing Core shl/shr have a modulo-64 count policy;
Surface emits guards before using them. No Core source, ABI, JSON, numeric default,
representation or count/capacity change is selected. Complement, rotations and
signed/modular shifts remain outside this slice. Finite tests add no native
theorem, deployment/performance result or whole-agent minimum 2× claim.
