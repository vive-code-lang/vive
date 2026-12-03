-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.CallTyping.Builder
import Std.Data.TreeMap.Lemmas

/-! Call preparation may append slots and issue new bindings. An earlier
    binding keeps its index, type and frame identity in the larger graph. -/
namespace Vive.Core.Check.CallTyping
open Elaboration Result

def Preserves (before after : Builder) := Grows before after ∧ after.calls = before.calls

theorem Preserves.refl (b : Builder) : Preserves b b := ⟨.refl _,rfl⟩
theorem Preserves.trans (a : Preserves b c) (h : Preserves c d) : Preserves b d := ⟨a.1.trans h.1,h.2.trans a.2⟩

theorem preserved_literal (ok : Builder.literal b d l n = .ok (c,key)) : Preserves b c := by
  refine ⟨literal ok,?_⟩
  simp only [Builder.literal,pure_bind] at ok
  repeat' first | obtain ⟨_,_,ok⟩ := bind_ok ok | split at ok | cases ok; rfl

theorem preserved_actual {b : Builder} (ok : PlaceOperands.actual rs d l b.toBuilder n f v = .ok (out,token)) :
    Preserves b {b with toBuilder := out} := ⟨⟨rfl,(Homes.actual ok).pref⟩,rfl⟩

abbrev Loans := Std.HashMap Nat Nat

structure Suffix (base now : Array Slot) (ls : Loans) : Prop where
  temps : Homes.Temps base now ls
  upper : ∀ (i j : Nat), ls[i]? = some j → j < now.size

theorem Suffix.initial (xs : Array Slot) : Suffix xs xs {} := ⟨.initial _,by simp⟩

theorem Suffix.le (ok : Suffix base now m) (i : Nat) : m.getD i now.size ≤ now.size := by
  rw [Std.HashMap.getD_eq_getD_getElem?]
  cases eq : m[i]?
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (ok.upper _ _ eq)

theorem Suffix.record (ok : Suffix base now m) (input : Nat) (from_ : base.size ≤ i) (lt : i < now.size) :
    Suffix base now (m.insert input i) := by
  refine ⟨ok.temps.record input from_,fun k j h => ?_⟩
  rw [Std.HashMap.getElem?_insert] at h
  split at h
  · cases h; exact lt
  exact ok.upper _ _ h

theorem Suffix.push (ok : Suffix base now m) (s : Slot) (plain : s.placeHome = none) :
    Suffix base (now.push s) m := ⟨ok.temps.push _ plain,fun _ _ h => by have := ok.upper _ _ h; simp; omega⟩

theorem Suffix.upgrade (ok : Suffix base now m) (i : Nat) :
    Suffix base (now.modify (m.getD i now.size) fun s => {s with ty := .mutbytes}) m :=
  ⟨ok.temps.upgrade _,fun _ _ h => by simpa using ok.upper _ _ h⟩

abbrev Work := MProd (Array Actual) (MProd Builder (MProd Loans (MProd (Array Line) (Array String))))

abbrev Working (b : Builder) (st : Work) :=
  st.2.1.originalArity = b.originalArity ∧ st.2.1.calls = b.calls ∧ Suffix b.slots st.2.1.slots st.2.2.1

theorem Working.preserves {m : Work} (w : Working a m) : Preserves a m.2.1 :=
  ⟨⟨w.1,(w.2.2.temps.valid (rs := []) (origin := "")).pref⟩,w.2.1⟩

theorem plain (size : j < n) : Located i (j,none) f ∧ Available slots n (j,none) :=
  ⟨by simp [Located],size,by simp⟩

theorem carry (size : j < n) (bounds : Bounds slots (k,w)) (pos : Positioned i (k,w))
    (allows : ¬(w.isSome && !s.ty.isByteView) = true) :
    Located i (j,w) s ∧ Available slots n (j,w) := by
  refine ⟨?_,size,bounds.2⟩
  intro win e
  refine ⟨pos win e,?_⟩
  change w = some win at e
  simpa [e] using allows

/-- The frame supplied to the final argument checker. -/
def finalFrame (visible : Proc) (first last : Builder) :=
  if last.slots.size == first.slots.size then first.frame visible else last.frame visible

theorem final_cells (init : At v first) (pre : Grows first last) :
    Homes.cells (finalFrame v first last) = Homes.frame last.slots := by
  unfold finalFrame
  split
  · rename_i size
    exact init.frame.trans (prefix_same pre.2 (eq_of_beq size).symm)
  exact (init.extend pre).frame

theorem final_caller (d : Proc) (a b : Builder) :
    (finalFrame d a b).origin = d.origin ∧ (finalFrame d a b).params = d.params := by
  unfold finalFrame Builder.frame
  repeat' split
  all_goals exact ⟨rfl,rfl⟩

inductive Issued (p : Program) (s : ProcedureScope) (ms : MethodTable) (d visible : Proc) (frame : Homes.Frame) : Op → Prop
  | mk (read : s.resolve d.origin n = .ok f) (sequence : Sequence 0 xs f.args)
      (bounds : ∀ a ∈ xs, Bounds (Homes.cells caller) a)
      (origin : caller.origin = visible.origin) (params : caller.params = visible.params)
      (retained : Homes.cells caller <+: frame) (resolved : resolveCall p ms caller f ts xs = .ok op) :
      Issued p s ms d visible frame op

theorem Issued.extend (h : Issued p s ms d v base op) (pref : base <+: more) : Issued p s ms d v more op := by
  obtain ⟨read,seq,bounds,origin,params,retained,resolved⟩ := h
  exact .mk read seq bounds origin params (retained.trans pref) resolved

def Table (p : Program) (s : ProcedureScope) (ms : MethodTable) (d v : Proc) (frame : Homes.Frame)
    (t : Std.TreeMap Nat (Op × Continuation)) :=
  ∀ (pc : Nat) op c, t[pc]? = some (op,c) → Issued p s ms d v frame op

theorem Table.empty : Table p s ms d v frame {} := by simp [Table]

theorem Table.extend (tab : Table p s ms d v frame t) (pref : frame <+: more) :
    Table p s ms d v more t := fun _ _ _ h => (tab _ _ _ h).extend pref

theorem Table.put (tab : Table p s ms d v frame t) (new_ : Issued p s ms d v frame op) :
    Table p s ms d v frame (t.insert i (op,c)) := by
  intro pc call k hit
  rw [Std.TreeMap.getElem?_insert] at hit
  split at hit
  · cases hit; exact new_
  exact tab _ _ _ hit

def Ready (p : Program) (s : ProcedureScope) (ms : MethodTable) (d v : Proc) (b : Builder) :=
  At v b ∧ Table p s ms d v (Homes.frame b.slots) b.calls

theorem Ready.move (ok : Ready p s ms d v b) (kept : Preserves b c) : Ready p s ms d v c := by
  obtain ⟨gain,same⟩ := kept
  refine ⟨ok.1.extend gain,?_⟩
  rw [same]
  exact ok.2.extend gain.2

end Vive.Core.Check.CallTyping
