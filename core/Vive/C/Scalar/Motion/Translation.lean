-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Motion.Affine

/-! An assignment translates the previous destination word by a
    constant when its coefficient on that destination is one.
    Zero translation preserves every equation using the word. -/
namespace Vive.C.Scalar.Motion

inductive Translation (n : Need) (key : Place) : Block → UInt64 → Prop where
  | write (q : Form) (e : Expr) (next : String) (form : Affine key n e q) (one : slope q = 1) :
      Translation n key (.transfer ⟨[],[.assign (.outer key) e],next⟩) q.offset

def Translation.read (n : Need) (key : Place) : (b : Block) → Option {delta // Translation n key b delta}
  | .transfer ⟨[],[.assign (.outer dst) e],next⟩ => do
    if same : dst = key then
      let f ← Affine.parse dst n e
      if h : slope f.val = 1 then return ⟨f.val.offset,by subst key; exact .write _ _ _ f.property h⟩
    none
  | _ => none

inductive Restored (n : Need) (b : Block) : Prop where
  | identity (key : Place) (available : key ∈ n.cells) (same : Translation n key b 0)

private def target? : Block → Option Place
  | .transfer ⟨[],[.assign (.outer dst) _],_⟩ => some dst
  | _ => none

def restored? (n : Need) (b : Block) : Option (PLift (Restored n b)) := do
  let key ← target? b
  if kept : key ∈ n.cells then
    let d ← Translation.read n key b
    if zero : d.val = 0 then return ⟨.identity key kept (by simpa [zero] using d.property)⟩
  none

end Vive.C.Scalar.Motion
