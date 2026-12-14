-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Transfer.Model
import Vive.C.Reader

/-! Parse the order and operands of each rejecting comparison and the
actual arguments of the subsequent memcpy or memmove. -/
namespace Vive.C.Resources.Transfer

open Read (skip after)

private def operand : Read Variable
  | .name "first" :: ts => some (.first,ts)
  | .name "stop" :: ts => some (.stop,ts)
  | .name "dest" :: ts => some (.dest,ts)
  | .name "buf" :: .symbol "->" :: .name "len" :: ts => some (.len,ts)
  | .name "buf" :: .symbol "->" :: .name "cap" :: ts => some (.cap,ts)
  | _ => none

private def quantity : Read Quantity := do
  let x ← operand
  if ← Read.accept "-" then return .diff x (← operand)
  return .one x

private def comparison : Read (Quantity × Quantity) := do
  return (← quantity,← after ">" quantity)

private def conditions : Read (List (Quantity × Quantity)) := do
  let first ← after "if (" comparison
  let more ← Read.many (after "||" comparison)
  skip ") return false;"
  return first :: more

private def arguments (name : String) : Read (Variable × Variable) := do
  skip ("unsigned char *bytes = buf->data; " ++ name ++ "(bytes +")
  let _ ← Read.accept "(size_t)"
  let dst ← operand
  let src ← after "* stride, bytes + (size_t)" operand
  skip "* stride,"
  return (dst,src)

def copy (header : String) : Option Body :=
  Read.function header "bool" "vv_buffer_copy_within" "vv_buffer *buf, uint64_t first, uint64_t stop, uint64_t dest, size_t stride" do
    let conds ← conditions
    skip "if (first != stop && first != dest) {"
    let (dst,src) ← arguments "memmove"
    let count ← after "(size_t)(" quantity
    skip ") * stride); } return true;"
    return ⟨.copy,conds,dst,src,count⟩

def extend (header : String) : Option Body :=
  Read.function header "bool" "vv_buffer_extend_within" "vv_buffer *buf, uint64_t first, uint64_t stop, size_t stride" do
    let conds ← conditions
    let count ← after "size_t count = (size_t)(" quantity
    skip "); if (count) {"
    let (dst,src) ← arguments "memcpy"
    skip "count * stride); buf->len += count; } return true;"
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
