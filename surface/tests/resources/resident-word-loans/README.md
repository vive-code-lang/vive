# Lexical resident word loans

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
