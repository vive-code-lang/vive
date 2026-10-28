# Core resource client primer

Return only one complete source file. Start with `import storage` and
`import library.vive`; the harness supplies the exact existing Core vector
library and its compaction dependency. The selected procedure signatures and
common operation semantics accompany this primer. Do not redefine the vector.
Implement public `proc surface_export` with the task's inputs and output words.

Core is line oriented, without braces or semicolons. `word` is unsigned 64-bit;
`Vector<word>` is the imported owning buffer alias. An entry declaration is:

```text
proc surface_export in n:word tag?:word value?:word ok = tag value err =
  locals temporary:word owner:Vector<word>
  le n 63 ?
  set tag 0
  set value n
  return ok
end
```

Inputs `name:word` start live; `name?:word` starts vacant. `ok = tag value`
retains incoming live slots and additionally returns tag/value. `err =` retains
incoming live slots and leaves output slots vacant. A complete explicit `ok`
or `err` list instead specifies exactly which argument slots remain live.
Locals are declared vacant with `locals`; scalar locals may remain live at
return, but every owning buffer must be consumed. `drop owner` consumes the
buffer and its residents. `drop word` vacates a live scalar when needed.
Do not consume a retained input: copy it into a local before passing it to a
consuming parameter. The checker follows slot occupancy at every branch join.

Instructions use live slots or unsigned literal operands, not expressions:

- `set dst a`; `add dst a b`, `sub dst a b`, `mul dst a b` use wrapping word
  arithmetic. Bound inputs/intermediates explicitly for the task's checked domain.
- `select.lt dst a b yes no`, `select.le`, `select.eq` choose a word. Both
  alternatives must be live operands or literals. A destination may also be an
  operand; inputs are read before the write.
- `le a b ?`, `lt a b ?`, `eq a b ?` continue if true and otherwise return the
  declared error context. Use these for preallocation input bounds. Once an owner
  is live, branch to its cleanup path rather than leak it through `?`.
- `lt a b -> yes no` (also le/eq) branches to two labels. `le a b else failed`
  falls through if true. Labels are `name:` on their own line; use `jump name`.
- `call helper arguments -> success refusal` applies the callee's declared live
  slots at each branch. `call helper arguments else failed` falls through on
  success; `call helper arguments ?` directly returns enclosing error on refusal.
  The latter is valid only when its occupancy/cleanup obligations permit it.
- `return ok` and `return err` finish the procedure. Define ordinary helpers with
  their own declared arguments and exits; compact loops/selects need no helper.

For this library, `vector_init<word> owner capacity` creates the owner on success
and retains capacity on both exits. `vector_push<word> owner item` retains owner,
consumes item on success, and retains item on refusal. Pass a live local item;
an input argument retained by the caller's return contract must not be consumed.
`vector_pop<word> owner item` requires vacant item, makes it live on success and
leaves it vacant on refusal. Drop/move a previous popped local before reusing
that vacant output slot. `drop owner` is the provider's exact terminal behavior;
no need to call a forwarding wrapper or reconstruct a Surface match tree.

Publish all task output words, including zero inactive payloads, on ordinary
reports. A trap returns error with those outputs vacant; the native exporter
leaves caller sentinels untouched. If outputs were written before a possible
trap, vacate them on that failure edge. Keep acquired buffers on every ordinary
error until consumed. Use idiomatic guards, selects, loops and shared procedures;
do not weaken bounds, replace real vector effects or inflate source to mirror
Surface's syntax.
