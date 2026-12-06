-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Literals.Rows
import ViveProofs.Codes.Lookup.Run

/-! Recover the concrete spelling worker from the checked graph.
    Both forms terminate with the result of the same packed query. -/
namespace ViveProofs.Codes.Lookup
open Vive.Core Reference
open Vive.Surface.Frame.CodeLookup.Packing (Item)

namespace Literals

open Vive.Surface.Frame.CodeLookup.Literals

def Code (q : CheckedProc) (keys : Array Item) (no : Nat) :=
  callable q ∧ VacantLocals q 2 ∧
  q.code[0]? = some (.step (.len 2 0) 1 1) ∧
  q.code[1]? = some (.step (.cmp .lt (.lit 0) (.reg 2)) 2 no) ∧
  q.code[2]? = some (.step (.cmp .le (.reg 2) (.lit (longest keys).toUInt64)) 3 no) ∧
  q.code[no]? = some (.ret false) ∧ Rows q 3 keys.toList

instance [DecidableEq Instr] : Decidable (Code q keys no) := by unfold Code; infer_instance

private instance : Decidable (Producer.Capacity xs) := decidable_of_iff
  (Vive.Surface.Frame.CodeLookup.Packing.count xs.size < 2^64 ∧ xs.size < 2^64 ∧ 8*Producer.wordsNeeded xs + 7 < 2^64)
  ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.buckets,h.rows,h.words⟩⟩

private instance : Decidable (Producer.Admissible xs) := decidable_of_iff
  ((xs.toList.map Prod.fst).Nodup ∧ ∀ it ∈ xs.toList, it.1 ≠ #[] ∧ it.2 < 2^64)
  ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.unique,h.bounds⟩⟩

structure Form (q : CheckedProc) (keys : Array Item) where
  miss : Nat
  code : Code q keys miss
  bounded : Bounded keys.toList (longest keys).toUInt64
  admissible : Producer.Admissible keys
  capacity : Producer.Capacity keys

def form? [DecidableEq Instr] (q : CheckedProc) (keys : Array Item) : Option (Form q keys) := do
  let some (.step _ _ miss) := (q.code[1]? : Option Instr) | none
  if ok : Code q keys miss ∧ Bounded keys.toList (longest keys).toUInt64 ∧
      Producer.Admissible keys ∧ Producer.Capacity keys then
    return ⟨miss,ok.1,ok.2.1,ok.2.2.1,ok.2.2.2⟩
  none

theorem Form.run (k : Form q keys) (a : Input) : Returns p q a (query (Producer.generated keys) a.data) := by
  obtain ⟨_,vacant,entry,filled,guard_,refusal,rows⟩ := k.code
  let result := query (Producer.generated keys) a.data
  have plan := resultFor k.admissible k.capacity a.data
  have limit : Finishes p q a 2 none result := by
    refine branch guard_ (a.n ≤ (longest keys).toUInt64) rfl ?_ ?_
    · exact fun _ => rows.run k.bounded plan none
    · intro long
      have miss : result = none := plan.miss (by
        intro it mem same
        have len : it.1.size = a.len := by simpa [Input.data] using congrArg List.length same
        apply long
        rw [UInt64.le_iff_toNat_le,a.size,←len]
        exact k.bounded it mem)
      rw [miss]
      exact refuse refusal
  have rest : Finishes p q a 1 none result := by
    refine branch filled (0 < a.n) rfl (fun _ => limit) ?_
    intro empty
    have len : a.len = 0 := by
      rw [UInt64.lt_iff_toNat_lt,a.size] at empty
      exact Nat.eq_zero_of_not_pos empty
    have nil : a.data = [] := List.eq_nil_of_length_eq_zero (by simpa [Input.data] using len)
    rw [show result = none by unfold result; rw [nil]; rfl]
    exact refuse refusal
  let init := #[Library.Bytes.view a.view,none,none,none]
  have setN : runOp a.policy init a.mem (.len 2 0) = .ok ⟨true,frame a none,a.mem⟩ := rfl
  obtain ⟨fuel,h⟩ := rest
  rw [Returns,Machine.frame,entry_vacant_locals vacant]
  exact ⟨fuel+1,h.before (Library.step entry setN)⟩

end Literals

inductive Worker (p : Checked) (q : CheckedProc) where
  | indexed (kernel : Kernel p q)
  | literals (keys : Array Item) (checked : Literals.Form q keys)

def Worker.image : Worker p q → Image
  | .indexed k => k.image
  | .literals keys _ => Producer.generated keys

def worker? [DecidableEq Instr] (p : Checked) (q : CheckedProc) (keys : Array Item) : Option (Worker p q) :=
  if Vive.Surface.Frame.CodeLookup.Literals.prefer keys then .literals keys <$> Literals.form? q keys
  else .indexed <$> kernel? p q

theorem Worker.run (k : Worker p q) (a : Input) : Returns p q a (query k.image a.data) := by
  cases k with
  | indexed k => exact k.run a
  | literals _ k => exact k.run a

theorem Worker.returns_iff (k : Worker p q) (a : Input) :
    Returns p q a out ↔ query k.image a.data = out :=
  ⟨fun h => Returns.unique (k.run a) h, fun eq => eq ▸ k.run a⟩

end ViveProofs.Codes.Lookup
