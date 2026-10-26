import Vive.Values.WindowFacts

namespace Vive.Values.Window

inductive Expr where
  | copy (a : Arg)
  | half (a : Arg)
  | add (a b : Arg)
  | sub (a b : Arg)
  | choose (a b : Arg)
  | length
  | unknown

def Expr.means (x : State) (w : UInt64) : Expr → Prop
  | .copy a => w = x.arg a
  | .half a => w = x.arg a >>> 1
  | .add a b => w = x.arg a + x.arg b
  | .sub a b => w = x.arg a - x.arg b
  | .choose a b => w = x.arg a ∨ w = x.arg b
  | .length => w.toNat ≤ x.length
  | .unknown => True

private def upper : Role → Bool
  | .base | .upper => true
  | _ => false

private theorem upper_sound {r : Role} (allowed : upper r = true) (h : r.holds b n len w) :
    w ≤ b + n / 2 := by cases r <;> simp_all [upper,Role.holds] <;> omega

def Expr.infer (f : Facts) : Expr → Role
  | .copy a => role f a
  | .half a => if role f a = .count then .half else .unknown
  | .add a b =>
    if (role f a = .base ∧ role f b = .half) ∨ (role f a = .half ∧ role f b = .base) then .upper else .unknown
  | .sub a b => if role f a = .count ∧ role f b = .half then .remaining else .unknown
  | .choose a b => if role f a = role f b then role f a
                    else if upper (role f a) && upper (role f b) then .upper else .unknown
  | .length => .length
  | .unknown => .unknown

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

inductive Action where
  | reset | keep | positive (arg : Arg) | write (dst : Nat) (expr : Expr)

def Action.permits : Action → State → State → Prop
  | .reset, _, _ => True
  | .keep, x, y => y = x
  | .positive a, x, y => y = x ∧ 0 < (x.arg a).toNat
  | .write d e, x, y => y.length = x.length ∧ (∀ j, j ≠ d → y.word j = x.word j) ∧ e.means x (y.word d)

def Action.apply (slots : Nat) (f : Facts) : Action → Facts
  | .reset => empty slots
  | .keep => f
  | .positive a => { f with positive := f.positive || role f a == .count }
  | .write d e => { f with tags := f.tags.mapIdx fun j t => if j = d then e.infer f else t }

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
    simp only [apply,Array.getElem?_mapIdx] at hit
    obtain ⟨old,found,rfl⟩ := Option.map_eq_some'.mp hit
    rw [same]
    by_cases h : j = d
    · subst j
      simpa using Expr.infer_sound fit written
    · simpa [h,others _ h] using fit.2.2 found

end Vive.Values.Window
