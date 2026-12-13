-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Decision.Model

/-! The linear boundary is the first resident strictly
    greater than the target. Binary search reaches the
    last equal resident when one exists and this insertion
    boundary otherwise. -/
namespace Vive.Core.Reference.Library.Collection

namespace Decision

def split (n : Nat) (key : Nat→Nat) := (List.range n).findIdx (fun i=>decide (1<key i))
def sorted (n : Nat) (key : Nat→Nat) := ∀ i j,i≤j → j<n → key i≤key j
structure Cut (n : Nat) (key : Nat→Nat) (u : Nat) : Prop where
  inside : u≤n
  side : ∀ i<n,i<u ↔ key i≤1
theorem linear (asc : sorted n key) : Cut n key (split n key) := by
  let u := split n key
  let pred := fun i=>decide (1<key i)
  have end_ (h : u<n) : 1<key u := by
    have fit : (List.range n).findIdx pred<(List.range n).length := by
      change u<(List.range n).length;simpa using h
    have q := List.findIdx_getElem (w:=fit)
    simpa [pred,u,split] using q
  refine ⟨by simpa [split] using List.findIdx_le_length (xs:=List.range n) (p:=pred),fun i hi=>⟨?_,?_⟩⟩
  · intro hit
    simpa [pred] using List.not_of_lt_findIdx (xs:=List.range n) (p:=pred) hit
  · intro h; apply Nat.lt_of_not_ge
    intro k
    change u≤i at k
    have := end_ (by omega)
    have := asc _ _ k hi
    omega
def hit (key : Nat→Nat) (u : Nat) := u>0 ∧ key (u-1)=1
instance : Decidable (hit key u) := inferInstanceAs (Decidable (_∧_))
def result (key : Nat→Nat) (u : Nat) : Nat×Bool := if hit key u then (u-1,true) else (u,false)
theorem Cut.found (c : Cut n key u) (asc : sorted n key) : hit key u ↔ ∃ i,i<n ∧ key i=1 := by
  have := c.inside
  constructor
  · intro ⟨a,b⟩;exact ⟨u-1,by omega,b⟩
  · rintro ⟨i,inside,eq⟩
    have := (c.side i inside).mpr (by omega)
    have := asc i (u-1) (by omega) (by omega)
    have := (c.side (u-1) (by omega)).mp (by omega)
    unfold hit;omega
theorem Cut.answers (c : Cut n key u) (asc : sorted n key) :
    let (pos,yes) := result key u
    if yes then pos<n ∧ key pos=1 ∧ (∀ j,j<n → key j=1 → j≤pos)
    else pos≤n ∧ (∀ j,j<n → (j<pos ↔ key j=0) ∧ (pos≤j ↔ 1<key j)) := by
  have inside := c.inside
  by_cases v : hit key u
  · simp only [result,if_pos v,↓reduceIte]
    refine ⟨by have:=v.1;omega,v.2,fun j h eq=>?_⟩
    have := (c.side j h).mpr (by omega);omega
  · simp only [result,if_neg v,Bool.false_eq_true,↓reduceIte]
    refine ⟨inside,fun j h=>?_⟩
    have keyNe : key j≠1 := fun e=>v ((c.found asc).mpr ⟨j,h,e⟩)
    have both := c.side j h;omega
def key (src : Slice) (f : Value→Nat) (i : Nat) := f (src.element i)

theorem finalComparison (chosen : u-1<u ↔ test (u-1)≤1) :
    (if test (u-1)=0 then u-1+1 else u-1, decide (test (u-1)=1)) = result test u := by
  unfold result
  by_cases nonempty : u>0
  · have low := chosen.mp (by omega)
    by_cases c : test (u-1)=1
    · simp [hit,nonempty,c]
    · have d : test (u-1)=0 := by omega
      simp [hit,d];omega
  · have z : u=0 := by omega
    subst u
    have neg : test 0>1 := by simp at chosen;omega
    simp [hit,show test 0≠0 by omega,show test 0≠1 by omega]

namespace Scan
def final (s : Scan) (f : Value→Nat) : Scan :=
  if h : s.active then (s.after (f s.query) h).final f else s
termination_by s.len
decreasing_by exact s.smaller (by assumption)
theorem complete (s : Scan) (f) : (s.final f).len=0 ∧ (s.final f).src=s.src := by
  rw [final];split
  · rename_i h; exact complete (s.after (f s.query) h) f
  · rename_i h;exact ⟨Nat.eq_zero_of_not_pos h,rfl⟩
termination_by s.len
decreasing_by exact s.smaller (by assumption)
def answer (s : Scan) := (s.base,s.hit)
def encloses (s : Scan) (u : Nat) := s.base≤u-1 ∧ u-1<s.base+s.len
private theorem shrinking (s : Scan) (h : s.active) (e : s.remaining≠0) (inv : s.encloses u)
    (chosen : s.mid<u ↔ o<2) : (s.after o h).encloses u := by
  change s.where_ o≤u-1 ∧ u-1<s.where_ o+s.remaining
  unfold where_
  rw [if_neg e]
  have nz : s.half≠0 := by intro zero; simp [remaining,zero] at e
  rw [remaining,if_neg nz]
  unfold encloses mid half active at *
  split <;> omega
private theorem singleton (s : Scan) (h : s.active) (e : s.remaining=0) (inv : s.encloses u)
    (chosen : s.mid<u ↔ test s.mid≤1) : (s.after (test s.mid) h).answer=Decision.result test u := by
  have len : s.len=1 := by unfold remaining half active at *; split at e <;> omega
  have b : s.base=u-1 := by unfold encloses at inv;omega
  have mid_ : s.mid=u-1 := by simp [mid,half,b,len]
  change (s.where_ (test s.mid),s.matched (test s.mid))=_
  rw [mid_] at chosen ⊢
  simp only [where_,matched,e,b,true_and,↓reduceIte]
  exact finalComparison chosen
theorem reaches (s : Scan) (f : Value→Nat) (bound : Cut s.src.data.size (key s.src f) u)
    (inv : s.encloses u) : (s.final f).answer=Decision.result (key s.src f) u := by
  have h : s.active := by unfold encloses active at *;omega
  let ord := f s.query
  let next := s.after ord h
  have chosen := bound.side s.mid (s.inside h)
  rw [final,dif_pos h]
  change (next.final f).answer=_
  by_cases e : s.remaining=0
  · have stop : ¬next.active := by change ¬0<s.remaining;omega
    rw [final,dif_neg stop];exact singleton s h e inv chosen
  · have code : s.mid<u ↔ ord<2 := by change s.mid<u ↔ ord≤1 at chosen;omega
    exact reaches next f bound (shrinking s h e inv code)
termination_by s.len
decreasing_by exact s.smaller (by assumption)
theorem search (src : Slice) (f : Value→Nat) (cut : Cut src.data.size (key src f) u) :
    ((start src).final f).answer=Decision.result (key src f) u := by
  have h := cut.inside
  by_cases e : src.data.size=0
  · have stop : ¬(start src).active := by change ¬0<src.data.size;omega
    rw [final,dif_neg stop,show u=0 by omega];simp [answer,start,Decision.result,Decision.hit]
  · exact reaches (start src) f cut (by simp [encloses,start];omega)
end Scan
def code (part : Bool) (w : UInt64) := if part then (if w.toNat=0 then 2 else 0) else w.toNat
theorem partition (src : Slice) (f : Value→UInt64)
    (fit : u≤src.data.size) (before : ∀ i<src.data.size,i<u ↔ (f (src.element i)).toNat≠0) :
    ((Scan.start src).final (code true ∘ f)).answer=(u,false) := by
  let test := key src (code true ∘ f)
  have laws (i) : (test i≤1 ↔ (f (src.element i)).toNat≠0) ∧ test i≠1 := by
    unfold test key Function.comp code
    by_cases h : (f (src.element i)).toNat=0 <;> simp [h]
  have c : Cut src.data.size test u := ⟨fit,fun i h=>(before i h).trans (laws i).1.symm⟩
  have no : ¬hit test u := fun h=>(laws _).2 h.2
  exact (Scan.search src _ c).trans (if_neg no)
end Decision

end Vive.Core.Reference.Library.Collection
