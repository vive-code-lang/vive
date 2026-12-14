-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Managed.Symbolic.Slots

namespace Vive.Core.Native.ObjectC.Managed.Symbolic
open Reference
open C.Objects.Managed.Symbolic (Env Above)

private def putFields (s : Template) (entries : List (Nat × Value)) :=
  entries.foldl (fun t (i,v) => write t i v) s

private theorem fields_put (s : Template) (entries : List (Nat × Value)) :
    slots e (putFields s entries) = entries.foldl (fun t (i,v) => t.set! i (some v)) (slots e s) := by
  induction entries generalizing s with
  | nil => rfl
  | cons pair tail ih =>
    rcases pair with ⟨i,v⟩
    change slots e (putFields (write s i v) tail) = _
    rw [ih,written]
    rfl

theorem emptied (s : Template) (ids : List Nat) :
    slots e (s.clear ids) = ids.foldl (fun s i => s.set! i none) (slots e s) := (world e).clear _ _

def records? (cut : Nat) (cfg : RunPolicy) (s : Template) (m : Memory) : (op : Op) → Option (Effect cut cfg s m op)
  | .object (.fill dst src n) => do
    let ⟨v,h⟩ ← live s src
    return ⟨true,write s dst (.record (List.replicate n v)),m,fun e _ => by
      simp only [runOp,objectOp,h e,written,bind,Except.bind]; rfl⟩
  | .scalar dst (.copy src) => do
    let ⟨v,h⟩ ← live s src
    return ⟨true,write s dst v,m,fun e _ => by
      simp only [runOp,scalarResult,h e,written,bind,Except.bind]; rfl⟩
  | .endLoans ids => some ⟨true,s.clear ids,m,fun e _ => by
      simp only [runOp,emptied]; rfl⟩
  | .pack dst ids => do
    let ⟨xs,h⟩ ← fields s ids
    return ⟨true,write (s.clear ids) dst (.record xs),m,fun e _ => by
      simp only [runOp,h e,written,emptied,bind,Except.bind]; rfl⟩
  | .unpack src ids => do
    let ⟨.record xs,h⟩ ← live s src | none
    return ⟨true,putFields (clear s src) (ids.zip xs),m,fun e _ => by
      simp only [runOp,h e,fields_put,cleared,bind,Except.bind]; rfl⟩
  | .borrow dst src path => do
    let ⟨v,h⟩ ← place s src path
    return ⟨true,write s dst (.reference v),m,fun e _ => by
      simp only [runOp,h e,written,bind,Except.bind]; rfl⟩
  | .scalar dst (.project src path) => do
    let ⟨v,h⟩ ← place s src path
    return ⟨true,write s dst v,m,fun e _ => by
      simp only [runOp,scalarResult,h e,written,bind,Except.bind]; rfl⟩
  | _ => none

end Vive.Core.Native.ObjectC.Managed.Symbolic
