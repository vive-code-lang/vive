-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Intervals.Folding.Condition
import ViveProofs.Parser.Pass
import ViveProofs.Inference.Package.Intervals.Bounds

/-! Relate the mutable constant checker to a condition on its typed
    tree. A diagnostic rules out every legal candidate. A returned
    interval contract is exactly the intersection of the incoming
    contract and the tree's condition. -/

namespace ViveProofs.Inference.Package.Intervals.Folding

open Vive.Surface Vive.Surface.Elaboration

open NumericRequirements (Legal)
open Constants (Fold)
open ViveProofs.Parser (Reads)

structure Success (c : Constants) (cond : Condition α) (v : α) (z : Constants) : Prop where
  view : Folding.view z = Folding.view c
  value : v = cond.value
  bounds : Bounds c.needs → Bounds z.needs
  domains : ∀ d, Legal d → (z.needs.accepts d ↔ c.needs.accepts d ∧ cond.accepts d)

def Decides (c : Constants) (cond : Condition α) : EStateM.Result String Constants α → Prop
  | .error _ _ => ∀ d, Legal d → ¬(c.needs.accepts d ∧ cond.accepts d)
  | .ok v z => Success c cond v z

def Computes (g : View) (op : Fold α) (cond : Condition α) := ∀ c, view c = g → Decides c cond (op c)

namespace Computes

variable {op : Fold α} {cond : Condition α}

theorem success (h : Computes (view c) op cond) (read : Reads op c v z) : Success c cond v z := by
  have found := h c rfl
  rw [read] at found
  exact found

theorem accepts (h : Computes (view c) op cond) (legal : Legal d) :
    (∃ v z, Reads op c v z ∧ z.needs.accepts d) ↔ c.needs.accepts d ∧ cond.accepts d := by
  constructor
  · rintro ⟨_,_,read,ok⟩
    exact ((h.success read).domains _ legal).mp ok
  · intro ok
    have result := h c rfl
    cases read : op c <;> rw [read] at result
    · exact ⟨_,_,read,(result.domains _ legal).mpr ok⟩
    · exact (result _ legal ok).elim

theorem pure (v : α) : Computes g (Pure.pure v) (Pure.pure v) :=
  fun _ _ => ⟨rfl,rfl,id,by simp⟩

theorem lift [Inhabited α] (x : Except String α) : Computes g (liftM x) (.checked x) := by
  cases x
  · exact fun _ _ _ _ h => h.2
  · exact pure _

theorem observe (h : ∀ (c : Constants), view c = g → Computes g (act c) cond) :
    Computes g (get >>= act) cond := fun c eq => h c eq c eq

theorem then_ {k : α → Fold β} {f : α → Condition β}
    (h : Computes g op cond) (next : ∀ v, Computes g (k v) (f v)) :
    Computes g (op >>= k) (cond >>= f) := by
  intro c eq
  have first := h c eq
  cases val : op c <;> rw [val] at first <;> simp only [Bind.bind,EStateM.bind,val]
  case error =>
    rintro d ok ⟨before,yes,_⟩
    exact first d ok ⟨before,yes⟩
  case ok x u =>
    obtain ⟨same,rfl,bounds,domains⟩ := first
    have second := next cond.value u (same.trans eq)
    cases after_ : k cond.value u <;> rw [after_] at second
    case error =>
      rintro d ok ⟨a,b,c⟩
      exact second d ok ⟨(domains d ok).mpr ⟨a,b⟩,c⟩
    case ok y z =>
      exact ⟨second.view.trans same,second.value,second.bounds ∘ bounds,fun d ok => by
        rw [second.domains d ok,domains d ok,and_assoc]⟩

theorem map (h : Computes g op cond) (f : α → β) : Computes g (f <$> op) (f <$> cond) := by
  rw [← bind_pure_comp,← bind_pure_comp]
  exact h.then_ fun x => pure (f x)

theorem ignored (h : Computes g op cond) : Computes g (discard op) (discard cond) :=
  h.map (fun _ => ())

end Computes

end ViveProofs.Inference.Package.Intervals.Folding
