-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Constants

/-! A folded expression denotes an optional integer and a predicate
    on legal candidate domains. Its denotation reads the solved type
    and call target of each site. Sequential checks intersect their
    domain predicates. -/

namespace ViveProofs.Inference.Package.Intervals.Folding

open Vive.Surface Vive.Surface.Elaboration

abbrev Key := Nat × Nat

structure View where
  path : String
  types : TypeEnv
  stored : Std.HashSet Key
  binder : Option Ty
  sites : Key → Option (Ty × Option CallTarget)

def view (c : Constants) : View :=
  ⟨c.path,c.types,c.stored,c.binder?,fun k => c.exprs[k]?.map (fun t => (t.type,t.call))⟩

def View.typeAt (g : View) (s : Key) := (g.sites s).map Prod.fst

def View.target (g : View) (s : Key) := (g.sites s).bind Prod.snd

def View.domain (g : View) (d : NumericDomain) (ty : Ty) := if g.binder = some ty then some d else g.types.domain ty

@[simp] theorem typeAt (c : Constants) (s : Key) : (view c).typeAt s = c.exprs[s]?.map ExprInfo.type := by
  simp [View.typeAt,view,Function.comp_def]

@[simp] theorem target (c : Constants) (s : Key) : (view c).target s = c.exprs[s]?.bind ExprInfo.call := by
  simp only [View.target,view]
  cases c.exprs[s]? <;> rfl

@[ext] structure Condition (α : Type) where
  value : α
  accepts : NumericDomain → Prop

instance : Monad Condition where
  pure x := ⟨x,fun _ => True⟩
  bind x k := ⟨(k x.value).value,fun d => x.accepts d ∧ (k x.value).accepts d⟩

@[simp] theorem pure_value (v : α) : (pure v : Condition α).value = v := rfl

@[simp] theorem pure_accepts (v : α) (d : NumericDomain) : (pure v : Condition α).accepts d := True.intro

@[simp] theorem bind_value (x : Condition α) (f : α → Condition β) : (x >>= f).value = (f x.value).value := rfl

@[simp] theorem bind_accepts (x : Condition α) (f : α → Condition β) (d : NumericDomain) :
    (x >>= f).accepts d ↔ x.accepts d ∧ (f x.value).accepts d := Iff.rfl

theorem same {x y : Condition α} (value : x.value = y.value) (accepted : ∀ d, x.accepts d ↔ y.accepts d) : x = y :=
  Condition.ext value (funext fun d => propext (accepted d))

instance : LawfulMonad Condition := LawfulMonad.mk' _
  (fun x => by
    change (x >>= pure) = x
    apply same <;> simp)
  (by intros; apply same <;> simp)
  (by intros; apply same <;> simp [and_assoc])

def Condition.test (p : NumericDomain → Prop) : Condition Unit := ⟨(),p⟩

def Condition.checked [Inhabited α] : Except String α → Condition α
  | .ok v => pure v
  | .error _ => ⟨default,fun _ => False⟩

end ViveProofs.Inference.Package.Intervals.Folding
