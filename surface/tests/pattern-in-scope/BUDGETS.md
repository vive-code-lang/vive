# Independent mixed-tail final budget derivation

Source reading and manual arithmetic only. No parser/helper/compiler import,
tests, query, build or target. budgets.json and eight complete sources fix the
expected final normalized8192 acceptance and8193 refusal for keep/replace and
equivalent ordinary-match controls. No behavior/runtime oracle is added.

The representation contract is metadata-only continuation handling: the selected
lexical tail occurs once, and the normalized count equals the explicit match.
An implementation adding semantic wrapper Nodes would need prior contract
review; it may not adjust this oracle after target feedback. Tokens, Binding,
Type, Function and list containers are not syntax Nodes for this scope counter.

## Count each rewritten return, not its original spelling

For `if v == 0 { return Err(0); }`, raw count is7:
if1 + comparison(binary/name/int)3 + return/Err-call/int3.
checking.result_value changes the constructor to result, keeping only payload0
in children. `_Expand.statements`' failure-return branch cleans
`value.children[0]`, the scalar payload; it does NOT save a second Err wrapper.

Rewritten error-return count under keep is10:

| Piece | Nodes |
| --- | ---: |
| Clean payload0/name and its carry bind |2|
| `close_reader` call + owner name |2|
| close Ok arm |1|
| close Err arm |1|
| close match |1|
| final return/Err-call/carry-name |3|
| Total |10|

Replace adds caught-name + assignment2, giving12. Add if1 and comparison3:
**keep14, replace16 per conditional**, not the initial approximate15/17.
These are separate flat conditionals; no deep propagation or recursive tail
duplication is required. `return Err(work_code)` has the same payload/name1 cost.

## Whole-file constant B

Every file contains exactly three private bodyless Reader prototypes, two
private scalar helpers, and public run. Prototypes contribute zero body Nodes.

- `echo(x)` returns Ok(x): return/call/name=3, before any padding.
- `pick(x)` contains an UNMARKED pattern then returns its selected value. Raw7;
  private normalized9: match1 + echo-call/name2 + two arms2 + fallback
  return/int2 + selected-success return/name2. The helper's final9 must remain
  charged even when its raw syntax is preserved for ordinary rechecking.
- Marked acquisition contributes7: match1 + open-call1 + two arms2 + acquisition
  refusal return/Err-call/error-name3. That refusal has no live owner and needs
  no scope cleanup. Marker construction's earlier temporary counter is reset
  before the final count, as in existing check_parsed.
- Main read-pattern fixed part excluding its selected tail is keep15/replace17:
  match1 + read-call/owner-name2 + two arms2 + rewritten terminal fallback10/12.
- Selected tail fixed part is10: `copy:Byte := pick(v)`3, explicit finalizer
  bind/propagate/call/owner-name4, return/Ok-call/copy-name3. Ownership.expression
  visits and consumes the close argument before checking propagate; h is then
  gone, so no failure_site acknowledgement or extra automatic cleanup is added.

Thus main contributes keep32/replace34; helpers contribute12. Whole-file
**Bkeep44, Breplace46**, before conditionals and padding. Ordinary explicit
match has the exact same semantic Nodes; placing the tail in the selected arm
changes its container position, not its count. Conversion metadata adds no Node.

Pads are deliberately in echo, a DIFFERENT function with no raw pattern:
`pad0:Byte := 0;` contributes bind/int2. Changing only that line to
`pad0 := Byte(0);` contributes bind/convert/int3. Parser creates a call; checking
changes it to convert; `_Expand.clean` changes convert back to call, preserving
the one expression Node. This is a definite+1 without invoking a compiler.

| Policy | Flat conditionals K | Typed pads P | Exact at-cap total | +1 form |
| --- | ---: | ---: | --- | --- |
| keep |581|7|44+14×581+2×7=8192|8193|
| replace |509|1|46+16×509+2=8192|8193|

Keep main is8166, echo17, pick9. Over-cap changes echo to18. Replace main8178,
echo5, pick9; over-cap changes echo to6. **Every function separately remains
below8192.** Resetting per function, omitting an unmarked helper or charging pick's
raw7 instead of normalized9 wrongly admits the over-cap file. The first excess
is exactly1, not a convenient multi-Node overshoot.

The S_LIMIT expectation fixes the cumulative FINAL phase and first disallowed
allocation8193. It does not invent a source span for that allocation before the
new metadata/elaboration traversal is frozen. Accepted cases require ordinary
checked/scalar-0/functions6/Core-admission-not-run and final count8192.

## Earlier budgets cannot mask this one

Raw mixed main fixed18: using/open2 + pattern/RHS/fallback6 + copy3 + close4 +
return3. Each conditional adds7. Raw pick7 is also snapshotted; echo has no raw
pattern. Cumulative raw snapshot is25+7K: keep4092, replace3588, unchanged by the
pad edit in echo. Match controls snapshot only pick7. All are below8192. Existing
pattern fallback-clone charges are small and unchanged; filler is in the selected
tail, not the cloned fallback. Keep original C17 raw8194-before-clone and C18
raw8192/normalized8200 graphs as separate regressions, not replacements.

## Manual lexer and physical size caps

Current parser.lex recognizes `==`, `:=`, `->`, `=>` and `..` as SINGLE tokens.
The repeated conditional has12 tokens. Typed pad has6; cast pad7. Fixed token
inventory is prefix72 + echo21 + pick28 + pattern-main65 =186. Ordinary match
replaces the18-token pattern line with27 tokens of header/arms/braces: +9.

| Source form | keep at/over | replace at/over |
| --- | --- | --- |
| pattern non-EOF tokens |7200 /7201|6300 /6301|
| match non-EOF tokens |7209 /7210|6309 /6310|

The lexer appends EOF after its8192-token guard; the table excludes that token.
All eight sources are ASCII; literal string byte counts are16,419–21,126, under
64KiB. Each is a standalone one-file Source graph, under256KiB, with constant
block nesting (ordinary match adds a single arm level). No lexer/compiler was
run to obtain these counts; JSON preserves the manual recipe and actual literal
byte lengths. Root must review the complete derivation before freezing.
