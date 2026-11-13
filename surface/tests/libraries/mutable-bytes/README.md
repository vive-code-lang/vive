# Checked mutable byte inputs

```vive
pub fill(edit input:Bytes,count:Count,value:Value)->Result[Count,Code] {
    for i in 0..count {
        stored:=store_byte(input,Index(i),value)?;
    }
    return Ok(count);
}
```

[The complete example](candidate.vive) binds private operations through an
explicit checked provider. A distinct internal capability preserves writable
`mutbytes`; API/context retain `Bytes` with `edit` and the separate
`scalar-0-mutable-bytes` profile. Existing readonly APIs and carriers stay intact.
No pointer, descriptor copy, allocator or new Core operation is introduced.

The original connector admits one standalone whole root, scalar outcomes and
helpers/control flow. [Call-local windows](windows/README.md) are now qualified
separately under S-LIBRARY-013. Imports, readonly reborrows, multiple roots,
host/Words/resource/record mixtures and escaping descriptors stay deferred.
[The contract](CONTRACT.md) defines the scope; parsing edit alone is insufficient.

## Independent behavior

| Qualified route | Reference | Native O0/O3 | Separate native intervals |
| --- | ---: | ---: | ---: |
| Hand-authored Core controls | 19 | 38 | 8 |
| Source inline request | 19 | 38 | 8 |
| Source shared request | 19 | 38 | 8 |

The original16 effects and three additive fill cases remain distinct. Actual
final bytes, result payloads and publication match independent manual answers.
The interval cohort separately checks nonempty input/result overlap, overlapping
result words, empty extent sharing output storage and null empty input. It is
not a Reference/source admission cohort or a native theorem.

The successful campaign is guarded at `6a6460b5d` plus the retained compiler
patch and one harness method-call correction. Core/Reference/native execution
uses captured executable identities, with no build/refresh in this campaign.
Reference consumes the previously refreshed Lean cache; native tools retain
their captured versions. All72 positive-campaign binaries retired1,132,992
logical bytes after consumers. Allocated blocks were not measured.

Writes are observable even when a later operation fails. Checked store refusal
changes no bytes; write-then-Err19 and write-then-Err0 preserve their writes and
exact errors. A later narrowing or invalid successful-read payload traps after
a prior write, preserving bytes while leaving result pointers untouched. The
zero-count fill skips a store even for value256; over-length fill preserves its
written prefix before Err7. Failure is not rollback.

## Preserved failures and transport correction

[The original packet](CASES.json) and [original controls](controls.vive) remain
unchanged. They incorrectly forecast named-sum Err0/Ok1 tags for builtin Result.
The established Result contract is **Ok0/Err1**, as independently cited in
[the separately frozen mapping](TRANSPORT.json). [Corrected controls](controls-result.vive)
change only tag constants. Semantic replies, values, final bytes and provider
behavior are unchanged; no compiler/language ABI was changed to fit a forecast.

The earlier19 Reference/38 native/eight native-only wrong-tag control campaign
is disqualified as Result ABI integration. The first Source mismatch returned
one actual length observation, with zero accepted comparison rows and no native
runs; those observations remain retained separately. [The diagnostic ledger](DIAGNOSTICS.md)
also preserves the initial zero-observation reversed-Core-move failure, new test
method-call typo and original raw-profile forecast. The existing raw S_VIEW
refusal is preserved rather than changing old readonly tests.

Nine Source methods pass in normal/optimized Python;73 existing readonly/count/
forwarding methods and81 unit methods pass normally. Both specs are D135/C146;
Core source/ABI/grammar/review lock are unchanged. Separate public tools pass four histories/14 actual CLI calls at `fa5ad89fa`: all
seven APIs, mutable context, a physical body edit with unchanged API and stale
replay refusal. This adds no post-edit runtime evidence. [Retained evidence](EVIDENCE.md) restores858 verified release members with both
positive and disqualified campaigns kept distinct; original scratch stays intact. Broader
resource/concurrency/traversal, performance/size and whole-agent gains stay open.
