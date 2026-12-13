-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Iteration.Discard.Loop
import Vive.Core.Reference.Library.Call

/-! Check public owner transfer, borrowed or editable length, drain
    recovery and both consuming finalizers on the selected graph. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Iteration

open Adapter

namespace Discard

/-- Forward the counted recovery loop through an ordinary two-slot call. -/
private def recoverCall (w : Worker p (Implementation Mode.recover.spec p)) (empty : VacantLocals proc 0)
    (site : proc.code[0]? = some (.step (.call w.name [] [0,1] []) yes no))
    (finish : proc.code[yes]? = some (.ret true)) :
    Implementation Mode.recover.spec p proc := by
  refine ⟨w.cert.cost.next.next,?_⟩
  intro x
  unfold Call.runs Machine.frame
  rw [entry_vacant_locals empty,show Array.replicate 0 (none : Option Value) = #[] from rfl,Array.append_empty]
  rw [Cost.next_bound,Cost.next_bound]
  refine w.call site rfl (w.cert.executes x) (Nat.le_refl 2) (ready:=(Mode.recover.spec x).out) rfl ?_
  exact ⟨_,ret finish,rfl⟩

def recover? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) :
    Option (Implementation Mode.recover.spec p proc) :=
  Mode.recover.certify? p proc <|> do
    let .step _ yes no ← proc.code[0]? | none
    let w ← Worker.find? p proc 0 (Mode.recover.certify? p)
    if h : VacantLocals proc 0 ∧ proc.code[0]? = some (.step (.call w.name [] [0,1] []) yes no) ∧
        proc.code[yes]? = some (.ret true) then
      return recoverCall w h.1 h.2.1 h.2.2
    none

end Discard

private def dispose {s : Bool} (w : Discard.Certificate p proc k) :
    let e := Inspect.env (.public_ (.release k)) (s := s)
    Summary e p (entry e proc #[Inspect.held k]) 0 :=
  ⟨true,#[.vacant],1,w.cost,false,fun x => by
    have done := w.disposes (policy := x.policy) (m := x.mem) x.valid
    cases k <;> exact done,by intro h; contradiction⟩

def reader [DecidableEq Instr] (p : Checked) : (op : Operation) → Inspect.Readers (.public_ op) p
  | .release k => fun s =>
    { Inspect.reader p (.public_ (.release k)) s with
      worker := fun proc args from_ => do
        if h : args = #[Inspect.held k] then
          if m : from_ = 0 then return m ▸ h ▸ dispose (← Discard.certify? p proc k)
        none }
  | op => Inspect.reader p (.public_ op)

structure Certificate (p : Checked) (proc : CheckedProc) (op : Operation) where
  shape : signature op proc
  worker : CheckedEffect p proc (.public_ op)

def certify? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (op : Operation) :
    Option (Certificate p proc op) := do
  if shape : signature op proc then return ⟨shape,← Inspect.check (reader p op) proc⟩
  none

theorem Certificate.call (d : Certificate p proc op) {c : Cursor} (v : c.Ready) :
    Returns p policy (d.worker.cost.bound (op.units c)) (Machine.frame proc (op.args c)) m
      true (op.output c) (op.final c m) :=
  d.worker.runs c v policy m

theorem Cursor.Ready.recover {c : Cursor} (v : c.Ready) (empty : c.len = 0) : c.table.Valid := by
  rw [Table.blank_of_zero c.table empty]
  exact Table.blank_valid v.layout

end Iteration

end Vive.Core.Reference.Library.WordMap
