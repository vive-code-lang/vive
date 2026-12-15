-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Declared.HomeCalls
import Vive.Core.Check.CallTyping.Inputs
import Std.Data.TreeMap.Lemmas

/-! Call preparation may append slots and issue new bindings. An earlier
    binding keeps its index, type and frame identity in the larger graph. -/
namespace Vive.Core.Check.CallTyping
open Elaboration Result

def At (visible : Proc) (b : Builder) :=
  b.originalArity = visible.slots.length ∧ Homes.cells visible <+: Homes.frame b.slots

theorem At.initial (d : Proc) : At d (Builder.initial d) := by
  simp [At,Builder.initial,Homes.frame,Homes.cells]

private theorem equal {xs ys : List α} (pref : xs <+: ys) (n : xs.length = ys.length) : xs = ys := by
  simpa [n] using List.prefix_iff_eq_take.mp pref

theorem At.frame (h : At d b) : Homes.cells (b.frame d) = Homes.frame b.slots := by
  unfold Builder.frame
  split
  · rename_i width
    exact equal h.2 (by simpa [Homes.cells,Homes.frame,h.1] using (eq_of_beq width).symm)
  simp [Homes.cells,Proc.slots,Homes.frame]

def Grows (b c : Builder) := c.originalArity = b.originalArity ∧ Homes.frame b.slots <+: Homes.frame c.slots

theorem Grows.refl (b : Builder) : Grows b b := ⟨rfl,by simp⟩

theorem Grows.trans (l : Grows b c) (r : Grows c e) : Grows b e := ⟨r.1.trans l.1,l.2.trans r.2⟩

theorem At.extend (h : At v b) (add : Grows b c) : At v c := ⟨add.1.trans h.1,h.2.trans add.2⟩

def Preserves (before after : Builder) := Grows before after ∧ after.calls = before.calls

theorem Preserves.refl (b : Builder) : Preserves b b := ⟨.refl _,rfl⟩
theorem Preserves.trans (a : Preserves b c) (h : Preserves c d) : Preserves b d := ⟨a.1.trans h.1,h.2.trans a.2⟩

theorem preserved_literal (ok : Builder.literal b d l n = .ok (c,key)) : Preserves b c := by
  have h := literal_keeps ok
  exact ⟨⟨h.arity,(Homes.literal (rs := []) ok).pref⟩,h.calls⟩

theorem preserved_actual {b : Builder} (ok : PlaceOperands.actual rs d l b.toBuilder n f v = .ok (out,token)) :
    Preserves b {b with toBuilder := out} := ⟨⟨rfl,(Homes.actual ok).pref⟩,rfl⟩

theorem Preserves.materialized (w : Materialization.Frame b args) : Preserves b args.builder :=
  ⟨⟨w.arity,(Homes.materialized (plan := {}) (rs := []) (origin := "") w.slots).pref⟩,w.calls⟩

inductive Issued (p : Program) (s : ProcedureScope) (ms : MethodLookup) (d visible : Proc) (frame : Homes.Frame) : Op → Prop
  | mk (read : s.resolveAt d.layoutSite issuer n = .ok f) (positions : Order 0 xs)
      (bounds : ∀ a ∈ xs, Bounds (Homes.cells caller) a)
      (origin : caller.origin = visible.origin) (params : caller.params = visible.params)
      (retained : Homes.cells caller <+: frame) (resolved : resolveCall p ms (.ofProc caller) f ts xs tokens = .ok op) :
      Issued p s ms d visible frame op

theorem Issued.extend (h : Issued p s ms d v base op) (pref : base <+: more) : Issued p s ms d v more op := by
  obtain ⟨read,seq,bounds,origin,params,retained,resolved⟩ := h
  exact .mk read seq bounds origin params (retained.trans pref) resolved

def Table (p : Program) (s : ProcedureScope) (ms : MethodLookup) (d v : Proc) (frame : Homes.Frame)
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

def Ready (p : Program) (s : ProcedureScope) (ms : MethodLookup) (d v : Proc) (b : Builder) :=
  At v b ∧ Table p s ms d v (Homes.frame b.slots) b.calls

theorem Ready.move (ok : Ready p s ms d v b) (kept : Preserves b c) : Ready p s ms d v c := by
  obtain ⟨gain,same⟩ := kept
  refine ⟨ok.1.extend gain,?_⟩
  rw [same]
  exact ok.2.extend gain.2

end Vive.Core.Check.CallTyping
