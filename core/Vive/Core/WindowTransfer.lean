-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.WindowBounds
import Vive.Core.IR.Comparison.Proof

/-! Interpret each window role and prove the transfers preserve it. -/
namespace Vive.Core.Window

/-- The scalar projection of a frame and the current length of one span. -/
structure State where
  word : Nat → UInt64
  length : Nat

def State.arg (x : State) : Arg → UInt64
  | .lit w => w
  | .reg i => x.word i

def Role.holds (b n len w : Nat) : Role → Prop
  | .unknown => True
  | .zero => w = 0
  | .length => w ≤ len
  | .base => w = b
  | .count => w = n
  | .half => w = n / 2
  | .upper => w ≤ b + n / 2
  | .remaining => w ≤ n - n / 2

def Fits (f : Facts) (x : State) (b n : Nat) :=
  b + n ≤ x.length ∧ (f.positive = true → 0 < n) ∧
    ∀ {j : Nat} {t : Role}, f.tags[j]? = some t → t.holds b n x.length (x.word j).toNat

def Valid (f : Facts) (x : State) := ∃ b n, Fits f x b n

theorem empty_sound : Valid (empty slots) x := by
  refine ⟨0,0,Nat.zero_le _,by simp [empty],?_⟩
  intro j t hit
  simp [empty, Array.getElem?_replicate] at hit
  exact hit.2 ▸ trivial

theorem role_sound (fit : Fits f x b n) (a : Arg) :
    (role f a).holds b n x.length (x.arg a).toNat := by
  cases a with
  | lit w => by_cases h : w = 0 <;> simp [role, State.arg, h, Role.holds]
  | reg i =>
    cases h : f.tags[i]? with
    | none => simp [role,h,Role.holds]
    | some t => simpa [role,h,State.arg] using fit.2.2 h

theorem join_right (valid : Valid r x) : Valid (join l r) x := by
  obtain ⟨b,n,fit⟩ := valid
  refine ⟨b,n,fit.1,fun h => fit.2.1 (Bool.and_eq_true_iff.mp h).2,?_⟩
  intro j t cell
  obtain ⟨a,c,_,right,rfl⟩ := Array.getElem?_zipWith_eq_some.mp cell
  split
  · exact fit.2.2 right
  · trivial

private theorem covered_sound {s t : Role} (a : s.holds b n len v) (c : t.holds b n len w)
    (fits : b + n ≤ len) (allowed : Role.covered s t = true) : v + w ≤ len := by
  cases s <;> cases t <;> simp_all [Role.covered,Role.holds] <;> omega

private theorem updated {tags : Array Role} {tag : Role} (hit : (tags.setIfInBounds i tag)[j]? = some t) :
    (j = i ∧ t = tag) ∨ (j ≠ i ∧ tags[j]? = some t) := by
  by_cases same : j = i
  · subst j
    simp_all [Array.getElem?_setIfInBounds]
  · simp_all [Ne.symm same]

theorem Config.rebase_sound (p : Config) (valid : Valid f x) : Valid (p.rebase f) x := by
  obtain ⟨b,n,fit⟩ := valid
  unfold rebase
  split
  · refine ⟨(x.word p.base).toNat,(x.word p.count).toNat,
      covered_sound (role_sound fit (.reg p.base)) (role_sound fit (.reg p.count)) fit.1 (by assumption),by simp,?_⟩
    intro j t hit
    rcases updated hit with ⟨rfl,rfl⟩ | ⟨_,rest⟩
    · rfl
    rcases updated rest with ⟨rfl,rfl⟩ | ⟨_,rest⟩
    · rfl
    simp only [Array.getElem?_replicate] at rest
    split at rest <;> cases rest
    trivial
  · exact empty_sound

def Expr.means (x : State) (w : UInt64) : Expr → Prop
  | .copy a => w = x.arg a
  | .half a => w = x.arg a >>> 1
  | .add a b => w = x.arg a + x.arg b
  | .sub a b => w = x.arg a - x.arg b
  | .choose a b => w = x.arg a ∨ w = x.arg b
  | .length => w.toNat ≤ x.length
  | .unknown => True

theorem Expr.bin_sound (fn : Bin) (a b : Arg) :
    (Expr.bin fn a b).means x (fn.eval (x.arg a) (x.arg b)) := by
  cases fn <;> try trivial <;> try rfl
  cases b with
  | reg => trivial
  | lit w => by_cases h : w = 1 <;> simp [Expr.bin, h, Expr.means, State.arg, IR.Bin.eval]

private theorem upper_sound {r : Role} (allowed : Role.isUpper r = true) (h : r.holds b n len w) :
    w ≤ b + n / 2 := by cases r <;> simp_all [Role.isUpper,Role.holds] <;> omega

theorem Expr.infer_sound {e : Expr} (fit : Fits f x b n) (actual : e.means x w) :
    (e.infer f).holds b n x.length w.toNat := by
  cases e with
  | copy a => exact actual ▸ role_sound fit a
  | length => exact actual
  | unknown => trivial
  | half a =>
    simp only [infer]
    split
    · rename_i h
      have size := role_sound fit a
      rw [h] at size
      change (x.arg a).toNat = n at size
      change w.toNat = n / 2
      rw [actual, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, size]
      rfl
    · trivial
  | add a c =>
    simp only [infer]
    split
    · rename_i selected
      have l := role_sound fit a
      have r := role_sound fit c
      change w.toNat ≤ b + n / 2
      rw [actual, UInt64.toNat_add]
      apply Nat.le_trans (Nat.mod_le ..)
      rcases selected with ⟨ha,hc⟩ | ⟨ha,hc⟩ <;> rw [ha] at l <;> rw [hc] at r <;> simp_all [Role.holds, Nat.add_comm]
    · trivial
  | sub a c =>
    simp only [infer]
    split
    · obtain ⟨ha,hc⟩ := ‹_ ∧ _›
      have l := role_sound fit a
      have r := role_sound fit c
      rw [ha] at l; rw [hc] at r
      change (x.arg a).toNat = n at l
      change (x.arg c).toNat = n / 2 at r
      have room : x.arg c ≤ x.arg a := UInt64.le_iff_toNat_le.mpr (by rw [l,r]; omega)
      change w.toNat ≤ n - n / 2
      rw [actual, UInt64.toNat_sub_of_le _ _ room, l, r]
      exact Nat.le_refl _
    · trivial
  | choose a c =>
    simp only [infer]
    split
    · rename_i same
      rcases actual with rfl | rfl
      · exact role_sound fit a
      · rw [same]; exact role_sound fit c
    · split
      · rename_i selected
        obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp selected
        rcases actual with rfl | rfl
        · exact upper_sound l (role_sound fit a)
        · exact upper_sound r (role_sound fit c)
      · trivial

def Action.permits : Action → State → State → Prop
  | .reset, _, _ => True
  | .keep, x, y => y = x
  | .positive a, x, y => y = x ∧ 0 < (x.arg a).toNat
  | .write d e, x, y => y.length = x.length ∧ (∀ j, j ≠ d → y.word j = x.word j) ∧ e.means x (y.word d)

abbrev Step (g : Analysis.FlowGraph Action) := g.Step Action.permits

theorem compare_sound (fn : Cmp) (a b : Arg) :
    (compare fn a b (fn.eval (x.arg a) (x.arg b))).permits x x := by
  unfold compare
  split
  · rename_i lit hi hit
    obtain ⟨l,h,_,read,lt⟩ := IR.WordRelation.strict_sound (read := fun a w => x.arg a = w)
      rfl rfl (fn.edge_sound (x.arg a) (x.arg b)) hit
    exact ⟨rfl, by rw [read]; omega⟩
  · rfl

theorem Action.apply_sound {a : Action} (valid : Valid f x) (effect : a.permits x y) :
    Valid (a.apply slots f) y := by
  cases a with
  | reset => exact empty_sound
  | keep => exact effect ▸ valid
  | positive arg =>
    obtain ⟨rfl,pos⟩ := effect
    obtain ⟨b,n,fit⟩ := valid
    refine ⟨b,n,fit.1,?_,fit.2.2⟩
    intro h
    rcases Bool.or_eq_true_iff.mp h with old | tag
    · exact fit.2.1 old
    · have count := role_sound fit arg
      rw [beq_iff_eq.mp tag] at count
      exact (show (y.arg arg).toNat = n from count) ▸ pos
  | write d e =>
    obtain ⟨same,others,written⟩ := effect
    obtain ⟨b,n,fit⟩ := valid
    refine ⟨b,n,same ▸ fit.1,fit.2.1,?_⟩
    intro j t hit
    rw [same]
    rcases updated hit with ⟨rfl,rfl⟩ | ⟨away,found⟩
    · exact Expr.infer_sound fit written
    · rw [others _ away]
      exact fit.2.2 found

end Vive.Core.Window
