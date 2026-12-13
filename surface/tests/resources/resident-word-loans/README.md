# Lexical resident word loans

## Borrow, copy and edit a vector entry

The [caller](history.vive) borrows a word from a vector, copies the
value, then replaces and pops the entry. The [imported helpers](cells.vive)
also return scalar and record fields, or the first matching index.
An element reference keeps its parent live until its last use.

```sh
./vive run surface/tests/resources/resident-word-loans/history.vive local 1 11 0 7
```

The result is `[0,11,7,264]`. The caller found the entry, saved 11
and read 7 after replacement. Popping 7 gives the check value 257 + 7.

Run the [tests](../../component/test_resident_word_loans.py) from the
repository root to compare Reference and native C on each packet.

```sh
lake -d core build vive surfaceCompiler nativeC collectionCases
python3 -m unittest surface.tests.component.test_resident_word_loans
```

| Entry | What it exercises | Input and output expectations |
| --- | --- | --- |
| `local` | Loan in a match arm | [8 queries](CASES.json) |
| `imported` | Private lender in another module | [Same 8 queries](../resident-word-modules/CASES.json) |
| `prefix` | End the loan at each while iteration | [8 prefix scans](../resident-word-loops/CASES.json) |
| `counted` | End the loan at each for iteration | [Same 8 scans](../resident-word-count/CASES.json) |
| `records` | Copy a pair and a nested record | [5 record results](../resident-record-returns/CASES.json) |
| `search` | Return the first match from inside a loop | [8 reused searches](../resident-copied-returns/CASES.json) |
| `conditional` | Convert only the selected value | [3 range checks](../resident-copied-returns/guard/CASES.json) |

The [observer](../../stdlib/vector-views/observer.c) also compares allocation
sizes, frees and untouched output slots on refusal. Its historical `trap`
label includes an ordinary error return. The Reference rows record faults
separately. The [Core controls](core/EXPECTED.json) use the current
`std.vector` import and retain the original instruction bodies.

## Historical provider adapter

One local Vector/finalizer family binds the real vector_get<word> producer to a
private lexical Cell. The direct Ok(cell) arm projects cell.value twice through
explicit Value conversions, then falls through. Parent replace/get/pop/release
happens only after the arm closes. This preserves the defining-module provider
authority; the earlier imported prototype refusal is separate historical data.

Eight independently authored histories cover copied values surviving replacement,
repeated projection, a passing inside-arm guard, empty/end/MAX refusal, a failing
guard inside the loan and a failing guard after normal arm closure. Copied get
controls use the same algorithm and guard values. The second projection is used
by an equality check; actual displaced/readback and pop contents validate the
later parent mutation. The trap paths preserve all four raw output sentinels.

The inside guard is Small(cell.value), before resident/adapter cleanup. The after
arm guard is Small(saved), after those scoped values are gone. Both must release
the original parent backing exactly once; NULL backing has one NULL free callback
and zero physical live blocks. Source mutation/escape while a loan is live belongs
to paired refused Source programs, never an unsafe runtime script.

INPUTS.json pins actor/manual data, real Core provider/helper/header, unchanged
Reference and unchanged c759 physical observer. Actual admitted Core and explicit
negative checks establish the modeled reference-before-adapter closure and
parent-loan restrictions. Free callbacks or sanitizers alone do not prove a
general loan lifetime theorem or native correctness.

```sh
python3 check.py --root /absolute/vive --output /tmp/fresh-resident-loan-run \
  --revision FULL_SOURCE --tools-source FULL_COMPILER --packet-revision FULL_PACKET \
  --lake /absolute/lake --cc /usr/sbin/cc --execute
```

Preparation is the default. First, all ordinary O0/O2 cells must pass: 36 commands,
32 Reference and64 native observations, four maps and eight owned ELFs. Only then
four O1 AddressSanitizer+UndefinedBehaviorSanitizer compile/run gates add eight
commands,32 native observations and four owned ELFs. Final forecast44 commands,
32 Reference,96 native, four maps,12 owned ELFs retired after complete success.
An unavailable/failing sanitizer is an actual failure with retained output, never
a silent skip. No full suite, generic/owning element, nested/loop/escaping loan,
public native Cell, performance/size/token or compiler-proof claim is introduced.
The helper performed only static AST/JSON checks; Root owns execution/publication.
