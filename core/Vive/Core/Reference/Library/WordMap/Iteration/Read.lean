-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Iteration.Discard.Loop

/-! Check public owner transfer, borrowed or editable length, drain
    recovery and both consuming finalizers on the selected graph. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Iteration

open Adapter

private def dispose {s : Bool} (w : Discard.Certificate p proc k) :
    let e := Inspect.env (.public_ (.release k)) (s := s)
    Summary e p (entry e proc #[Inspect.held k]) 0 :=
  ⟨true,#[.vacant],1,w.cost,false,fun x => by
    have done := w.disposes (policy := x.policy) (m := x.mem) x.valid
    cases k <;> exact done,by intro h; contradiction⟩

private def reader [DecidableEq Instr] (p : Checked) : (op : Operation) → Inspect.Readers (.public_ op) p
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
