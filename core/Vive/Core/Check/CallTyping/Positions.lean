-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Arguments
import Vive.Core.Typing.Operands

/-! Pairing call operands with formals. The compact IR stores projected
    windows separately with their original formal positions. -/
namespace Vive.Core.Check.CallTyping

abbrev Actual := Nat × Option CallWindow

def indices (xs : List Actual) := xs.map Prod.fst
def projections (xs : List Actual) := xs.filterMap Prod.snd

def Positioned (pos : Nat) (a : Actual) := ∀ w, a.2 = some w → w.position = pos

inductive Order : Nat → List Actual → Prop where
  | nil : Order i []
  | cons (located : Positioned i a) (more : Order (i+1) xs) : Order i (a::xs)

def Located (i : Nat) (a : Actual) (s : Slot) :=
  ∀ w, a.2 = some w → w.position = i ∧ s.ty.isWindow = true

inductive Sequence : Nat → List Actual → List Slot → Prop where
  | nil : Sequence i [] []
  | cons (at_ : Located i a s) (more : Sequence (i+1) xs fs) : Sequence i (a::xs) (s::fs)

variable {xs : List Actual} {fs : List Slot} {i : Nat}

theorem Sequence.width (seq : Sequence i xs fs) : (indices xs).length = fs.length := by
  induction seq <;> simp_all [indices]

theorem Sequence.window (seq : Sequence i xs fs) (hit : w ∈ projections xs) :
    ∃ j a s, w.position = i+j ∧ fs[j]? = some s ∧ (a,s) ∈ xs.zip fs ∧ a.2 = some w ∧ s.ty.isWindow := by
  induction seq with
  | nil => contradiction
  | @cons i a s xs fs where_ later ih =>
    have tail (m : w ∈ projections xs) :
        ∃ j b f, w.position = i+j ∧ (s::fs)[j]? = some f ∧ (b,f) ∈ (a::xs).zip (s::fs) ∧ b.2 = some w ∧ f.ty.isWindow := by
      obtain ⟨j,b,f,pos,there,mem,win,byte⟩ := ih m
      exact ⟨j+1,b,f,by omega,there,.tail _ mem,win,byte⟩
    cases e : a.2 with
    | none => exact tail (by simpa [projections,e] using hit)
    | some v =>
      have both : w = v ∨ w ∈ projections xs := by simpa [projections,e] using hit
      rcases both with rfl | rest
      · obtain ⟨pos,byte⟩ := where_ _ e
        exact ⟨0,a,s,pos,rfl,.head _,e,byte⟩
      · exact tail rest

theorem Sequence.lower (seq : Sequence i xs fs) (hit : w ∈ projections xs) : i ≤ w.position := by
  obtain ⟨_,_,_,pos,_⟩ := seq.window hit
  omega

theorem Sequence.unique (seq : Sequence i xs fs) : ((projections xs).map (·.position)).Nodup := by
  induction seq with
  | nil => simp [projections]
  | @cons i a s xs fs where_ later ih =>
    cases e : a.2 with
    | none => simpa [projections,e] using ih
    | some v =>
      have fresh : v.position ∉ (projections xs).map (·.position) := by
        rintro hit
        obtain ⟨w,m,eq⟩ := List.mem_map.mp hit
        have lo := later.lower m
        have pos := (where_ v e).1
        omega
      simpa [projections,e] using (List.nodup_cons.mpr ⟨fresh,ih⟩)

abbrev Substitution := List (String × Ty)

def rows (bs : Substitution) (xs : List Actual) (fs : List Slot) : List WindowActual :=
  xs.zipWith (fun a f => ⟨a.1,f.ty.subst bs,a.2⟩) fs

private def getWindow (ws : List CallWindow) (j : Nat) := ws.find? (·.position == j)

private theorem below (seq : Sequence i xs fs) (lt : j < i) : getWindow (projections xs) j = none := by
  apply List.find?_eq_none.mpr
  intro w m
  have lo := seq.lower m
  simpa using (show w.position ≠ j by omega)

private theorem at_head (where_ : Located i a s) (later : Sequence (i+1) xs fs) :
    getWindow (projections (a::xs)) i = a.2 := by
  cases e : a.2 with
  | none => simpa [projections,e] using (below later (Nat.lt_succ_self i))
  | some w => simp [projections,e,getWindow,(where_ w e).1]

private theorem skip (where_ : Located i a s) (lt : i < j) :
    getWindow (projections (a::xs)) j = getWindow (projections xs) j := by
  cases e : a.2 with
  | none => simp [projections,e]
  | some w => simp [projections,e,getWindow,(where_ w e).1,Nat.ne_of_lt lt]

private def unpack (bs : Substitution) (ws : List CallWindow) (idx : Nat) (xs : List Actual) (fs : List Slot) : List WindowActual :=
  (((indices xs).zip fs).zipIdx idx).map fun ((slot,f),j) => ⟨slot,f.ty.subst bs,getWindow ws j⟩

private theorem pack (seq : Sequence i xs fs) (look : ∀ j, i ≤ j → getWindow ws j = getWindow (projections xs) j) :
    unpack bs ws i xs fs = rows bs xs fs := by
  induction seq with
  | nil => rfl
  | @cons i a s xs fs where_ later ih =>
    change WindowActual.mk a.1 (s.ty.subst bs) (getWindow ws i) :: unpack bs ws (i+1) xs fs =
      WindowActual.mk a.1 (s.ty.subst bs) a.2 :: rows bs xs fs
    rw [look i (Nat.le_refl i),at_head where_ later,ih (fun j h => (look j (by omega)).trans (skip where_ h))]

theorem Sequence.actuals {q : Proc} (seq : Sequence 0 xs q.args) :
    Typing.actuals q ts (indices xs) (projections xs) = rows (q.params.zip ts) xs q.args :=
  pack seq (fun _ _ => rfl)

theorem Sequence.views (seq : Sequence i xs fs) (hit : a ∈ rows bs xs fs) (window : a.window.isSome) :
    a.formal.isWindow := by
  induction seq with
  | nil => contradiction
  | @cons _ b f _ _ loc _ ih =>
    rcases List.mem_cons.mp hit with rfl | rest
    · obtain ⟨w,p⟩ := Option.isSome_iff_exists.mp window
      have view := (loc w p).2
      change (f.ty.subst bs).isWindow
      cases ty : f.ty <;> simp [ty,Ty.isWindow,Ty.isByteView,Ty.isTypedView] at view
      all_goals simp [Ty.subst,Ty.isWindow,Ty.isByteView,Ty.isTypedView]
    · exact ih rest

end Vive.Core.Check.CallTyping
