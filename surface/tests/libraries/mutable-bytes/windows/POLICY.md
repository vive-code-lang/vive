# Independent mutable-window example policy

Freeze this policy and its literal expected observations before the Source body
or window compiler change. The interface is declarations only. All outcomes use
builtin Result: Ok tag0, Err tag1, followed by the scalar payload. A trap publishes
neither word. These are not declaration-order tags of a named sum.

Reuse the exact existing ../provider.vive. Its checked writes validate byte index
and value before writing; store refusal is7, write_then_refuse writes then returns
19. Load refusal is11. Preserve exact codes; no rollback or invented code.

Private size_child returns byte_length on its entire incoming descriptor.
Private nested_child stores value at index0 of input[1..3]. Private
refusing_child uses write_then_refuse at that same relative window/index.

Public direct calls store_byte(input[first..last],index,value). Public measure
calls size_child on that window. Public nested calls nested_child on that window,
propagates its Err unchanged, then returns byte_length of the original parent.
Thus successful nested edits must use two relative offsets, and the caller must
regain its complete descriptor before measuring it.

Public repeat stores a at index0 of input[1..3], then b at index1 of input[3..5],
propagating either Err unchanged. Then obtain the parent length. Return
Ok(Word(a_result)*100+Word(b_result)+Word(parent_length)), retaining all ordinary
Word conversion/intermediate guards. Each result is the actual provider result,
not the argument substituted for it. Repeated windows are sequential loans.

Public recovered calls refusing_child(input[first..last],value). Its Ok branch
returns Ok(Word(value_result)). On Err(code), obtain the original parent length
and return Ok(Word(length)*100+Word(code)), propagating a length Err unchanged.
This deliberately recovers the child error into an observable size/code pair.

Private mark stores value at index, propagates any Err and then returns position.
Private late_value stores103 at index0, propagates any Err and returns its value
argument. Public ordered evaluates one store_byte call with its view argument
input[mark(input,0,101,first)?..mark(input,1,102,last)?], index0, and value argument
late_value(input,value)?. Return the successful Byte as Ok(Word(result)), or
propagate Err unchanged. Endpoint effects precede geometry checks; invalid
geometry skips late_value and the target provider.

Public later stores value at index0 of input[first..last], propagates Err, then
narrows guard to Small0..7. Return Ok(Word(stored)+Word(small)). An invalid Small
retains the write and leaves both result words unpublished. Public refuse directly
returns write_then_refuse(input[first..last],index,value).

## Separately labelled loop composition

Private fill_child reuses the exact whole-root fill body/policy from the parent
candidate: for original indices0..<count call store_byte(input,Index(i),value)?,
then return Ok(count). Do not preflight length or narrow value to Byte. Public
loop_window returns fill_child(input[first..last],count,value). The control reuses
parent controls-result.vive core_fill through a retained-carrier frame adapter;
no independent loop algorithm is rewritten. Its one row is separate from14 main
window histories. Neither repeated physical stores nor callback counts are claimed.
