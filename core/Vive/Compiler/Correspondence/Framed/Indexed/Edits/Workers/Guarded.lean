-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers.Route

/-! Follow the word-length check at each compaction along the path.
    Direct exchanges and sparse occupancy tests have no size guard. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers
open Core Reference

def Hop.mode : Hop → Mode
  | .field .. => .dense
  | .cell _ k => k

def admitted (u : Numbers) (v : Reference.Value) : Path → Bool
  | [] => true
  | h::hs => ((h.mode.read? v (h.position u)).any fun child => admitted u child hs)

def Representable (u : Numbers) (v : Reference.Value) : Path → Prop
  | [] => True
  | h::hs => (h.mode = .cursor → (buffer v).2.size < UInt64.size) ∧
      ∀ child, cell? v (h.position u) = some child → Representable u child hs

theorem Representable.unguarded (h : ∀ a ∈ ks, Hop.mode a ≠ .cursor) : Representable u v ks := by
  induction ks generalizing v with
  | nil => trivial
  | cons a rest ih =>
    obtain ⟨head,tail_⟩ := List.forall_mem_cons.mp h
    exact ⟨fun eq => (head eq).elim,fun _ _ => ih tail_⟩

private theorem read_full (bound : mode = Mode.cursor → (buffer v).2.size < UInt64.size) :
    Mode.read? mode v i = cell? v i := by
  unfold Mode.read?
  split
  · rename_i guarded
    have fit := bound guarded
    cases v <;> try rfl
    simp only [buffer] at fit
    simp only [UInt64.toNat_ofNat_of_lt' fit]
    split <;> rename_i h
    · rfl
    · exact (Array.getElem?_eq_none (Nat.le_of_not_gt h)).symm
  · rfl

theorem Representable.exact (fit : Representable u v ks) : admitted u v ks = (select v (ords u ks)).isSome := by
  induction ks generalizing v with
  | nil => rfl
  | cons h hs ih =>
    simp only [admitted,ords,List.map_cons,select,read_full fit.1]
    cases get : cell? v (h.position u) with
    | none => rfl
    | some child => exact ih (fit.2 _ get)

def Resulting (v : Reference.Value) (it : Reference.Value) (is : List Nat) (ok : Bool) (next out : Reference.Value) :=
  if ok then replace v it is = some (next,out) else select v is = none ∧ next = v ∧ out = it

theorem Resulting.accepted (h : Resulting v it is ok next out) : ok = (select v is).isSome := by
  cases ok
  · rw [h.1]; rfl
  · rw [(replaced h).1]; rfl

theorem Resulting.others (h : Resulting v it is ok next out) (apart : Disjoint other is) :
    select next other = select v other := by
  cases ok
  · rw [h.2.1]
  · exact siblings h apart

def Guarded (u : Numbers) (v it : Reference.Value) (path : Path) (ok : Bool) (next out : Reference.Value) :=
  ok = admitted u v path ∧ if ok then replace v it (ords u path) = some (next,out) else next = v ∧ out = it

theorem Guarded.exact (h : Guarded u v it path ok next out) (fit : Representable u v path) :
    Resulting v it (ords u path) ok next out := by
  cases ok
  · exact ⟨by simpa using fit.exact.symm.trans h.1.symm,h.2⟩
  · exact h.2

end Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers
