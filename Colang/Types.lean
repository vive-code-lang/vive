import Colang.Resource

/-!
Products, sums and opaque type parameters in the value-moving fragment. A handle and
a scalar both execute as one word. Ownership is an interpretation of a typed value.
Pattern matching exposes only the active alternative. The value machine can copy any
word or discard either half of a pair, including words that represent live handles.
-/
namespace Colang.Types

open Colang.Resource (Owner Policy)

inductive Ty where
  | word
  | handle (policy : Policy)
  | param (index : Nat)
  | pair (a b : Ty)
  | sum (a b : Ty)
  deriving DecidableEq, Repr

def Ty.free : Ty → Bool
  | .word => true
  | .handle _ | .param _ => false
  | .pair a b | .sum a b => a.free && b.free

inductive Value where
  | word (bits : Nat)
  | pair (a b : Value)
  | left (a : Value)
  | right (b : Value)
  deriving DecidableEq, Repr

/-- A generic argument may have any representation, with any ownership interpretation.
    Neither the checker nor the value machine calls this specification. -/
abbrev Meaning := Nat → Value → Option (List Owner)

inductive Carries (ρ : Meaning) : Ty → Value → List Owner → Prop where
  | word : Carries ρ .word (.word n) []
  | handle : Carries ρ (.handle p) (.word n) [⟨n, p⟩]
  | param : ρ i v = some owned → Carries ρ (.param i) v owned
  | pair : Carries ρ a x xs → Carries ρ b y ys → Carries ρ (.pair a b) (.pair x y) (xs ++ ys)
  | left : Carries ρ a x xs → Carries ρ (.sum a b) (.left x) xs
  | right : Carries ρ b y ys → Carries ρ (.sum a b) (.right y) ys

private theorem free_empty (v : Carries ρ t x owned) (ok : t.free = true) : owned = [] := by
  induction v <;> simp_all [Ty.free]

/-- Type arguments on injections specify the other alternative. -/
inductive Op (Annotation : Type) where
  | keep | copy | first | second | swap | distribute
  | left (other : Annotation) | right (other : Annotation)
  deriving Repr

def Op.infer : Op Ty → Ty → Option Ty
  | .keep, t => some t
  | .copy, t => if t.free then some (.pair t t) else none
  | .first, .pair a b => if b.free then some a else none
  | .second, .pair a b => if a.free then some b else none
  | .swap, .pair a b => some (.pair b a)
  | .distribute, .pair (.sum a b) c => some (.sum (.pair a c) (.pair b c))
  | .left other, t => some (.sum t other)
  | .right other, t => some (.sum other t)
  | _, _ => none

def Op.run : Op ann → Value → Option Value
  | .keep, x => some x
  | .copy, x => some (.pair x x)
  | .first, .pair x _ => some x
  | .second, .pair _ y => some y
  | .swap, .pair x y => some (.pair y x)
  | .distribute, .pair (.left x) y => some (.left (.pair x y))
  | .distribute, .pair (.right x) y => some (.right (.pair x y))
  | .left _, x => some (.left x)
  | .right _, x => some (.right x)
  | _, _ => none

inductive Expr (Annotation : Type) where
  | op (p : Op Annotation)
  | thenDo (f g : Expr Annotation)
  | fields (f g : Expr Annotation)
  | casesOnSum (f g : Expr Annotation)
  deriving Repr

def Expr.infer : Expr Ty → Ty → Option Ty
  | .op p, t => p.infer t
  | .thenDo f g, t => (f.infer t).bind g.infer
  | .fields f g, .pair a b => do return .pair (← f.infer a) (← g.infer b)
  | .casesOnSum f g, .sum a b => do
    let l ← f.infer a
    let r ← g.infer b
    if l = r then some l else none
  | _, _ => none

def Expr.run : Expr ann → Value → Option Value
  | .op p, x => p.run x
  | .thenDo f g, x => (f.run x).bind g.run
  | .fields f g, .pair x y => do return .pair (← f.run x) (← g.run y)
  | .casesOnSum f _, .left x => f.run x
  | .casesOnSum _ g, .right y => g.run y
  | _, _ => none

private def Conserves (ρ : Meaning) (result : Option Value) (t : Ty) (before : List Owner) : Prop :=
  ∃ y after, result = some y ∧ Carries ρ t y after ∧ after.Perm before

private theorem op_sound (op : Op Ty) (has : Carries ρ a x owned) (ok : op.infer a = some b) :
    Conserves ρ (op.run x) b owned := by
  cases op with
  | keep => simp [Op.infer] at ok; subst b; exact ⟨_, _, rfl, has, .rfl⟩
  | left t => simp [Op.infer] at ok; subst b; exact ⟨_, _, rfl, .left has, .rfl⟩
  | right t => simp [Op.infer] at ok; subst b; exact ⟨_, _, rfl, .right has, .rfl⟩
  | copy =>
    by_cases h : a.free = true
    · simp [Op.infer, h] at ok
      subst b
      exact ⟨_, _, rfl, .pair has has, by simp [free_empty has h]⟩
    · simp [Op.infer, h] at ok
  | first =>
    cases has <;> simp [Op.infer] at ok
    rename_i l r hl hr
    obtain ⟨h, rfl⟩ := ok
    exact ⟨_, _, rfl, hl, by simp [free_empty hr (by assumption)]⟩
  | second =>
    cases has <;> simp [Op.infer] at ok
    rename_i l r hl hr
    obtain ⟨h, rfl⟩ := ok
    exact ⟨_, _, rfl, hr, by simp [free_empty hl (by assumption)]⟩
  | swap =>
    cases has <;> simp [Op.infer] at ok
    subst b
    exact ⟨_, _, rfl, .pair (by assumption) (by assumption), List.perm_append_comm⟩
  | distribute =>
    cases has <;> simp [Op.infer] at ok
    rename_i ha hb
    cases ha <;> simp [Op.infer] at ok
    · subst b; exact ⟨_, _, rfl, .left (.pair (by assumption) hb), .rfl⟩
    · subst b; exact ⟨_, _, rfl, .right (.pair (by assumption) hb), .rfl⟩

/-- Check once with abstract types. Under every interpretation, each call runs and
    its result owns precisely the original owners (identities *and* policies). -/
theorem infer_sound (e : Expr Ty) (has : Carries ρ a x owned) (ok : e.infer a = some b) :
    ∃ y after, e.run x = some y ∧ Carries ρ b y after ∧ after.Perm owned := by
  induction e generalizing a b x owned with
  | op p => exact op_sound p has ok
  | thenDo f g ihf ihg =>
    cases hf : f.infer a with
    | none => simp [Expr.infer, hf] at ok
    | some c =>
      obtain ⟨y, ys, runF, tyF, permF⟩ := ihf has hf
      obtain ⟨z, zs, runG, tyG, permG⟩ := ihg tyF (by simpa [Expr.infer, hf] using ok)
      exact ⟨z, zs, by simp [Expr.run, runF, runG], tyG, permG.trans permF⟩
  | fields f g ihf ihg =>
    cases has <;> simp [Expr.infer] at ok
    rename_i a1 x1 xs a2 x2 ys left right
    cases hf : f.infer a1 <;> cases hg : g.infer a2 <;> simp [hf, hg] at ok
    subst b
    obtain ⟨v, vs, runF, tyF, permF⟩ := ihf left hf
    obtain ⟨w, ws, runG, tyG, permG⟩ := ihg right hg
    exact ⟨_, _, by simp [Expr.run, runF, runG], .pair tyF tyG, permF.append permG⟩
  | casesOnSum f g ihf ihg =>
    cases has <;> simp [Expr.infer] at ok
    · rename_i l x r hl
      cases hf : f.infer l <;> cases hg : g.infer r <;> simp [hf, hg] at ok
      obtain ⟨_, rfl⟩ := ok
      exact ihf hl hf
    · rename_i r y l hr
      cases hf : f.infer l <;> cases hg : g.infer r <;> simp [hf, hg] at ok
      obtain ⟨rfl, rfl⟩ := ok
      exact ihg hr hg

def Op.mapTypes (f : α → β) : Op α → Op β
  | .keep => .keep
  | .copy => .copy
  | .first => .first
  | .second => .second
  | .swap => .swap
  | .distribute => .distribute
  | .left t => .left (f t)
  | .right t => .right (f t)

def Expr.mapTypes (f : α → β) : Expr α → Expr β
  | .op p => .op (p.mapTypes f)
  | .thenDo l r => .thenDo (l.mapTypes f) (r.mapTypes f)
  | .fields l r => .fields (l.mapTypes f) (r.mapTypes f)
  | .casesOnSum l r => .casesOnSum (l.mapTypes f) (r.mapTypes f)

def Expr.erase (e : Expr Ty) : Expr Unit := e.mapTypes (fun _ => ())

private theorem map_run (e : Expr α) (f : α → β) (x : Value) :
    (e.mapTypes f).run x = e.run x := by
  induction e generalizing x with
  | op p =>
    cases p <;> cases x <;> try rfl
    rename_i l _
    cases l <;> rfl
  | thenDo _ _ l r => simp [Expr.mapTypes, Expr.run, l, funext r]
  | fields _ _ l r | casesOnSum _ _ l r => cases x <;> simp [Expr.mapTypes, Expr.run, l, r]

theorem erase_run (e : Expr Ty) (x : Value) : e.erase.run x = e.run x := map_run ..

def Ty.subst (s : Nat → Ty) : Ty → Ty
  | .word => .word
  | .handle p => .handle p
  | .param i => s i
  | .pair a b => .pair (a.subst s) (b.subst s)
  | .sum a b => .sum (a.subst s) (b.subst s)

private theorem free_subst (s : Nat → Ty) (a : Ty) (h : a.free = true) : (a.subst s).free = true := by
  induction a <;> simp_all [Ty.free, Ty.subst]

private theorem op_subst (s : Nat → Ty) (p : Op Ty) (ok : p.infer a = some b) :
    (p.mapTypes (Ty.subst s)).infer (a.subst s) = some (b.subst s) := by
  cases p with
  | keep | left | right => simp_all [Op.infer, Op.mapTypes, Ty.subst] <;> subst b <;> rfl
  | copy =>
    obtain ⟨h, rfl⟩ := (by simpa [Op.infer] using ok : a.free = true ∧ a.pair a = b)
    simp [Op.mapTypes, Op.infer, Ty.subst, free_subst _ _ h]
  | first | second | swap =>
    cases a <;> simp_all [Op.infer, Op.mapTypes, Ty.subst, free_subst] <;> subst b <;> rfl
  | distribute =>
    cases a <;> simp_all [Op.infer, Op.mapTypes]
    rename_i l r
    cases l <;> simp_all [Op.infer, Ty.subst] <;> subst b <;> rfl

/-- An accepted generic definition stays accepted when its type parameters are
    instantiated, even if they expand into types containing owned resources. -/
theorem instantiate (e : Expr Ty) (s : Nat → Ty) (ok : e.infer a = some b) :
    (e.mapTypes (Ty.subst s)).infer (a.subst s) = some (b.subst s) := by
  induction e generalizing a b with
  | op p => exact op_subst s p ok
  | thenDo f g l r =>
    cases hf : f.infer a with
    | none => simp [Expr.infer, hf] at ok
    | some t =>
      simpa [Expr.mapTypes, Expr.infer, l hf] using r (by simpa [Expr.infer, hf] using ok : g.infer t = some b)
  | fields f g l r =>
    cases a <;> simp_all [Expr.infer]
    rename_i x y
    cases hf : f.infer x <;> cases hg : g.infer y <;> simp_all [Expr.mapTypes, Ty.subst, Expr.infer] <;> subst b <;> rfl
  | casesOnSum f g l r =>
    cases a <;> simp_all [Expr.infer]
    rename_i x y
    cases hf : f.infer x <;> cases hg : g.infer y <;> simp_all [Expr.mapTypes, Ty.subst, Expr.infer] <;> subst b <;> rfl

/-- Substitution leaves the entire erased instruction tree identical. A backend
    still needs to account for payload layout when selecting machine operations. -/
theorem same_erased_code (e : Expr Ty) (s : Nat → Ty) :
    (e.mapTypes (Ty.subst s)).erase = e.erase := by
  unfold Expr.erase
  induction e with
  | op p => cases p <;> rfl
  | thenDo _ _ l r | fields _ _ l r | casesOnSum _ _ l r => simp [Expr.mapTypes, l, r]

/-- Pair an outcome with its input value. Keep the value on success, or return
    it alongside the error on failure. The selected variant contains the sole
    copy. No part of this operation needs to know the representation of `t`. -/
def attachStatus (t : Ty) : Expr Ty :=
  .thenDo (.op .distribute) (.casesOnSum
    (.thenDo (.op .second) (.op (.left (.pair t .word))))
    (.thenDo (.op .swap) (.op (.right t))))

def recoverValue : Expr Ty := .casesOnSum (.op .keep) (.op .first)

theorem attach_typed (t : Ty) :
    (attachStatus t).infer (.pair (.sum .word .word) t) = some (.sum t (.pair t .word)) := by
  simp [attachStatus, Expr.infer, Op.infer, Ty.free]

theorem recover_typed (t : Ty) : recoverValue.infer (.sum t (.pair t .word)) = some t := by
  simp [recoverValue, Expr.infer, Op.infer, Ty.free]

/-- Success and failure return the same concrete input value even for a
    completely opaque type argument. -/
theorem recover_both (t : Ty) (x : Value) (code : Nat) :
    let p := (attachStatus t).thenDo recoverValue
    p.run (.pair (.left (.word code)) x) = some x ∧
    p.run (.pair (.right (.word code)) x) = some x := ⟨rfl, rfl⟩

namespace Examples

private def payload : Value := .pair (.word 7) (.right (.word 19))
private def payloadTy : Ty := .pair (.handle .mustFinish) (.sum .word (.handle .auto))

example : Carries (fun _ _ => none) payloadTy payload [⟨7, .mustFinish⟩, ⟨19, .auto⟩] :=
  .pair .handle (.right .handle)

example : (attachStatus (.param 0)).run (.pair (.right (.word 5)) payload) =
    some (.right (.pair payload (.word 5))) := rfl

-- Losing the owner's word in an error branch is observable in the raw evaluator.
private def errorCodeOnly : Expr Ty := .casesOnSum (.op .keep) (.op .second)
example : errorCodeOnly.infer (.sum .word (.pair payloadTy .word)) = none := rfl
example : errorCodeOnly.run (.right (.pair payload (.word 5))) = some (.word 5) := rfl

-- An unknown representation cannot be freely copied. This raw execution would
-- give two handles to the same resource if the word carries a handle.
example : Op.copy.infer (.param 0) = none ∧ Op.copy.infer (.handle .auto) = none := ⟨rfl, rfl⟩
example : (Op.copy : Op Unit).run (.word 7) = some (.pair (.word 7) (.word 7)) := rfl

-- Matching recovers the freedom to duplicate an ordinary field even when the
-- unselected alternative may own arbitrary resources.
private def tagCopy (t : Ty) : Expr Ty := .casesOnSum
  (.thenDo (.op .copy) (.op (.left t))) (.op (.right (.pair .word .word)))
example : (tagCopy (.param 0)).infer (.sum .word (.param 0)) =
    some (.sum (.pair .word .word) (.param 0)) := rfl
example : (tagCopy (.param 0)).run (.left (.word 3)) =
    some (.left (.pair (.word 3) (.word 3))) := rfl
example : (tagCopy (.param 0)).run (.right payload) = some (.right payload) := rfl

end Examples

end Colang.Types
