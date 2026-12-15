-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Storage.Control
import Vive.C.Filling

/-! The control interpreter uses abstract addresses.
    For a complete recognized fill, execute its stores in index order.
    Filling.run_ordered proves the ordered schedule preserves the reply
    and both stores at every physical alignment. -/
namespace Vive.C.Storage.Parser
open Control (Statement)

private def location : Scalar.Place → Term
  | .name id => .name id
  | .field x id => .field (location x) id
  | .deref x => .deref (location x)

private def operand : Scalar.Expr → Option Term
  | .literal ty x => some (.literal ⟨ty,x⟩)
  | .load (.outer p) => some (location p)
  | .cast .u64 x => (operand x).map (.cast .u64)
  | .binary .le x y => do return .binary .le (← operand x) (← operand y)
  | .andAlso x y => do return .logical true (← operand x) (← operand y)
  | _ => none

def filling : Read (Statement α) := do
  let b ← Filling.Parser.block
  let valid ← liftM (operand b.guard_)
  let lo ← liftM (operand (b.first.getD (Exchange.len b.dst)))
  let hi ← liftM (operand b.stop)
  let descriptor := location b.dst
  let t := Ty.named b.elem
  let len := Term.field descriptor "len"
  let data := Term.cast (.ptr t false) (.field descriptor "data")
  let j := Term.name "j"
  let end_ := Term.name "end"
  let save := fun name ty src => Statement.declare ⟨name,ty,some src,false,none⟩
  let write := Statement.act (.assign (.index data j) (.name "value"))
  let next := Statement.act (.discard (.bump j true false))
  let loop := Statement.repeat_ (some (.binary .lt j end_)) true write next
  let grow := Statement.choose (.binary .lt len end_) (.act (.assign len end_)) .nil
  let size := Ty.named "size_t"
  let entries := Statement.scope (.seq (save "j" size (.name "start")) loop)
  let seed := location b.seed
  let value := if b.fields.isEmpty then seed else
    .initializer b.elem (b.fields.map some) (b.fields.foldr (fun name tail => .cons (.field seed name) tail) .nil)
  let body := [save "start" size lo,save "end" size hi,save "value" t value,
    entries,grow].foldr Statement.seq .nil
  let transfer := Statement.choose (.binary .lt lo hi) (.scope body) .nil
  return .choose valid (.seq transfer (.finish (.label b.yes))) (.finish (.label b.no))

end Vive.C.Storage.Parser
