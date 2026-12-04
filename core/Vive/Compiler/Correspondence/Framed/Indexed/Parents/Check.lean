-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Parents.Plan

/-! A lookup either addresses a named place or consumes an
    enclosing expression materialized before its subscript begins.
    Each materialized field consumes a similarly identified value. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed
open Core

theorem Cells.Prepared.unique {x : Cells.Query} {l r : Cells.Layout} (a : Cells.Prepared x p q l) (b : Cells.Prepared x p q r) :
    l = r := by
  have first := Except.ok.inj (a.first.symm.trans b.first)
  have source := IR.Arg.reg.inj (Except.ok.inj (a.root.symm.trans b.root))
  have result := IR.Arg.reg.inj (Except.ok.inj (a.output.symm.trans b.output))
  have sub := Except.ok.inj (a.index.1.symm.trans b.index.1)
  cases l
  cases r
  cases first
  cases source
  cases result
  cases sub
  rfl

namespace Parents
def Available (pool : List Producer) (p : Frame.Order.Program) (q : CheckedProc) (x : Cells.Query) (l : Cells.Layout) :=
  if x.snapshot then ∃ src, Plan pool p q x.owner src ∧ Captures src p q l else Named x p q l

def Accessible (pool : List Producer) (p : Frame.Order.Program) (q : CheckedProc) (x : Fields.Query) :=
  ∃ f src, Field.Located x p q f ∧ Plan pool p q x.owner src ∧ MemberOf src p q f

def Producer.valid (pool : List Producer) (p : Frame.Order.Program) (q : CheckedProc) : Producer → Prop
  | .cell x => ∀ l, Cells.Prepared x p q l → Available pool p q x l
  | .field x => Accessible pool p q x
  | _ => True

private def checkInput (pool : List Producer) (p : Frame.Order.Program) (q : CheckedProc) (table : Sites p q)
    (x : Cells.Query) (l : Cells.Layout) : Result (PLift (Available pool p q x l)) := do
  if prev : x.snapshot then
    let m ← resolve pool p q table pool.length x.input x.owner
    let kept ← supply m.val p q table l.src l.index.first l.pc
    return ⟨by simp only [Available,prev,↓reduceIte]; exact ⟨m.val,m.property,kept.down⟩⟩
  else
    let root ← named x p q table l
    return ⟨by simpa only [Available,prev,↓reduceIte] using root.down⟩

private def check (pool : List Producer) (p : Frame.Order.Program) (q : CheckedProc) (table : Thunk (Result (Sites p q))) :
    (z : Producer) → Result (PLift (z.valid pool p q))
  | .cell x => do
    let l ← Cells.layout x p q
    let input ← checkInput pool p q (← table.get) x l.val
    return ⟨fun r h => l.property.unique h ▸ input.down⟩
  | .field x => do
    let t ← table.get
    let f ← locateField x p q t
    let m ← resolve pool p q t pool.length x.input x.owner
    let kept ← supply m.val p q t f.val.copy.src f.val.pc f.val.pc
    return ⟨f.val,m.val,f.property,m.property,kept.down⟩
  | .view _ | .resident _ => .ok ⟨True.intro⟩

def CheckedInputs (prog : Framed.Program) (p : Frame.Order.Program) (q : CheckedProc) :=
  ∀ x ∈ producers prog, x.valid (producers prog) p q

private def verify (pool : List Producer) (p : Frame.Order.Program) (q : CheckedProc) (table : Thunk (Result (Sites p q))) :
    (xs : List Producer) → Result (PLift (∀ x ∈ xs, x.valid pool p q))
  | [] => .ok ⟨by simp⟩
  | x::xs => do
    let valid ← (check pool p q table x).mapError fun e => s!"{x.output}: {e}"
    let rest ← verify pool p q table xs
    return ⟨List.forall_mem_cons.mpr ⟨valid.down,rest.down⟩⟩

def all (prog : Framed.Program) (p : Frame.Order.Program) (q : CheckedProc) (table : Thunk (Result (Sites p q))) :
    Result (PLift (CheckedInputs prog p q)) :=
  let pool := producers prog
  verify pool p q table pool

theorem CheckedInputs.cell (h : CheckedInputs prog p q) (mem : x ∈ prog.lookups.toList) (input : Cells.Prepared x p q l) :
    Available (producers prog) p q x l :=
  h (.cell x) (by simpa [producers] using mem) l input

theorem CheckedInputs.field (h : CheckedInputs prog p q) (mem : x ∈ prog.fieldReads.toList) :
    Accessible (producers prog) p q x :=
  h (.field x) (by simpa [producers] using mem)

end Parents
end Vive.Compiler.Correspondence.Framed.Indexed
