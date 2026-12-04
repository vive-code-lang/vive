-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Transfer.Model
import Vive.C.Scalar.Header.Tokens

/-! Parse the order and operands of each rejecting comparison and the
actual arguments of the subsequent memcpy or memmove. -/
namespace Vive.C.Resources.Transfer

open Scalar (Tokens)
open Scalar.Header (functionTokens consume complete)

private def operand : Tokens → Option (Variable × Tokens)
  | .name "first" :: ts => some (.first,ts)
  | .name "stop" :: ts => some (.stop,ts)
  | .name "dest" :: ts => some (.dest,ts)
  | .name "buf" :: .symbol "->" :: .name "len" :: ts => some (.len,ts)
  | .name "buf" :: .symbol "->" :: .name "cap" :: ts => some (.cap,ts)
  | _ => none

private def quantity (ts : Tokens) : Option (Quantity × Tokens) := do
  let (x,ts) ← operand ts
  let .symbol "-" :: rest := ts | return (.one x,ts)
  let (y,ts) ← operand rest
  return (.diff x y,ts)

private def chain : Nat → Tokens → Option (List (Quantity × Quantity) × Tokens)
  | 0,_ => none
  | k+1,ts => do
    let (left,.symbol ">" :: ts) ← quantity ts | none
    let (right,ts) ← quantity ts
    if let .symbol "||" :: tail := ts then
      let (pairs,end_) ← chain k tail
      return ((left,right)::pairs,end_)
    return ([(left,right)],← consume ") return false;" ts)

private def begins (header name tail : String) := do
  let params := "vv_buffer *buf, uint64_t first, uint64_t stop, " ++ tail ++ "size_t stride"
  let ts ← functionTokens header name params
  chain ts.length (← consume "if (" ts)

private def arguments (name : String) (ts : Tokens) := do
  let ts ← consume ("unsigned char *bytes = buf->data; " ++ name ++ "(bytes +") ts
  let (dst,ts) ← operand ((consume "(size_t)" ts).getD ts)
  let (src,ts) ← operand (← consume "* stride, bytes + (size_t)" ts)
  return (dst,src,← consume "* stride," ts)

def copy (header : String) : Option Body := do
  let (conds,ts) ← begins header "vv_buffer_copy_within" "uint64_t dest, "
  let ts ← consume "if (first != stop && first != dest) {" ts
  let (dst,src,ts) ← arguments "memmove" ts
  let (count,ts) ← quantity (← consume "(size_t)(" ts)
  complete ") * stride); } return true; }" ts
  return ⟨.copy,conds,dst,src,count⟩

def extend (header : String) : Option Body := do
  let (conds,ts) ← begins header "vv_buffer_extend_within" ""
  let (count,ts) ← quantity (← consume "size_t count = (size_t)(" ts)
  let (dst,src,ts) ← arguments "memcpy" (← consume "); if (count) {" ts)
  complete "count * stride); buf->len += count; } return true; }" ts
  return ⟨.extend,conds,dst,src,count⟩

def parse (header : String) : Mode → Option Body
  | .copy => copy header
  | .extend => extend header

def checked (header : String) := copy header == some (expected .copy) && extend header == some (expected .extend)

theorem parsed (ok : checked header) (m : Mode) : parse header m = some (expected m) := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  cases m
  · exact eq_of_beq a
  · exact eq_of_beq b

end Vive.C.Resources.Transfer
