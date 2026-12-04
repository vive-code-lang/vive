-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Records

/-! A hinted source judgment produces a result, an
    ordered list of conversion operands and targets,
    and the ordinary operand requirements. The
    equality pass realizes all its ground derivations. -/
namespace ViveProofs.Inference.Bodies.Conversions
open Vive.Surface Vive.Surface.Elaboration Unification

abbrev Policy (γ β : Type) := Rule γ (β × Hints)

def plain (rule : Rule γ β) : Policy γ β := fun g x ds => rule g x.1 ds ∧ x.2 = []

def both (r : Reading α β) : Reading (α × Suggestions) (β × Hints) :=
  ⟨fun x σ => (r.value x.1 σ,hints x.2 σ),
    fun n x => r.bounded n x.1 ∧ Scoped n x.2,fun b _ _ eq => Prod.ext (r.captures b.1 _ _ eq) (b.2.agree eq)⟩

structure Issued (read_ : Reading α β) (q : Problem) (ctx : Assignment → γ) (spec : Policy γ β)
    (x : α) (z : Problem) (cs : Checks) (hs : Suggestions) (phase := Phase.expression) : Prop where
  values : Generated (both read_) (erase q) ctx spec (x,hs) (erase z) cs phase
  records : Records q z hs

theorem Issued.move (h : Issued r q ctx spec v z cs hs phase) : Moves q z cs phase := h.values.state
theorem Issued.bound (h : Issued r q ctx spec v z cs hs phase) : r.bounded z.store.size v := h.values.result.1
theorem Issued.scoped (h : Issued r q ctx spec v z cs hs phase) : Scoped z.store.size hs := h.values.result.2

theorem Issued.sound (h : Issued r q ctx spec v z cs hs phase) (m : Model z.store σ) :
    spec (ctx σ) (r.value v σ,hints hs σ) (demands σ cs) := h.values.sound σ m

theorem Issued.complete (h : Issued r q ctx spec v z cs hs phase) (m : Model q.store σ) (src : spec (ctx σ) (t,input) ds) :
    ∃ τ, Model z.store τ ∧ AgreesOn q.store.size σ τ ∧ r.value v τ = t ∧ hints hs τ = input ∧ demands τ cs = ds := by
  obtain ⟨τ,n,eq,val,uses⟩ := h.values.complete σ (t,input) ds m src
  exact ⟨τ,n,eq,(Prod.mk.inj val).1,(Prod.mk.inj val).2,uses⟩

def Describes (r : Reading α β) (q : Problem) (ctx : Assignment → γ) (spec : Policy γ β)
    (result : EStateM.Result String Problem α) (phase := Phase.expression) : Prop :=
  match result with
  | .ok x z => ∃ cs hs, Issued r q ctx spec x z cs hs phase
  | .error .. => ∀ σ out ds, Model q.store σ → ¬spec (ctx σ) out ds

theorem lift (h : Defines r q ctx rule result phase) : Describes r q ctx (plain rule) result phase := by
  cases result with
  | error => exact fun σ val uses model ok => h σ val.1 uses model ok.1
  | ok x z =>
    obtain ⟨cs,made⟩ := h
    refine ⟨cs,[],⟨erased made.state,⟨made.result,by simp [Scoped]⟩,
      fun σ m => ⟨made.sound σ m,rfl⟩,?_⟩,Records.same made.state.same.defaults⟩
    rintro σ ⟨v,h⟩ ds m ⟨valid,rfl⟩
    obtain ⟨τ,n,agree,value,uses⟩ := made.complete σ v ds m valid
    exact ⟨τ,n,agree,Prod.ext value rfl,uses⟩

theorem Describes.congr_model {r : Reading α β} (h : Describes r q ctx spec result phase)
    (eqv : ∀ σ, Model q.store σ → ∀ t ds, spec (ctx σ) t ds ↔ spec' (ctx' σ) t ds) :
    Describes r q ctx' spec' result phase := by
  cases result with
  | error => exact fun σ t ds m h' => h σ t ds m ((eqv σ m t ds).mpr h')
  | ok v z =>
    obtain ⟨cs,hs,old,hints_⟩ := h
    exact ⟨cs,hs,⟨old.state,old.result,fun σ m => (eqv σ (old.state.preserves σ m) _ _).mp (old.sound σ m),
      fun σ t ds m p => old.complete σ t ds m ((eqv σ m _ _).mpr p)⟩,hints_⟩

theorem Describes.congr {r : Reading α β} (h : Describes r q ctx spec result phase)
    (eqv : ∀ σ t ds, spec (ctx σ) t ds ↔ spec' (ctx' σ) t ds) :
    Describes r q ctx' spec' result phase := h.congr_model (fun σ _ => eqv σ)

end ViveProofs.Inference.Bodies.Conversions
