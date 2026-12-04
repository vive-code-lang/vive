-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Layout.Order.Coverage
import ViveProofs.Effects.Environment.Declarations.Prepared
import ViveProofs.Effects.Environment.Providers

/-! The original insertion of cached layouts at declaration validation
    is visible on the checked module, including after provider binding
    and ownership checking. -/
namespace ViveProofs.Surface.Layout.Order
open Vive.Surface Layout Values
open Vive.Core.Result (bind_ok)
open ViveProofs.Effects
open ViveProofs.Effects.Environment.Declarations (erase validated post grants)
open ViveProofs.Effects.Environment (common provider_common imported)

/-- Reconstructing the cache from the retained declarations reproduces
    the table stored in this type environment. -/
def Constructed (e : TypeEnv) := layoutValues e = .ok e.layouts

theorem Constructed.domain (h : Constructed e) : k ∈ e.layouts ↔ Vertex e k := Order.domain h

theorem Constructed.complete (h : Constructed e) : Complete e := covered h

theorem Constructed.width (h : Constructed e) (t : Ty) : e.width t = slots e.layouts t := h.complete.width _

theorem validate_cache (ok : validate units e = .ok out) : Constructed out := by
  obtain ⟨_,hit,rfl⟩ := validated ok
  exact hit

theorem environment_cache (ok : Elaboration.environment units imp = .ok env) : Constructed env := by
  obtain ⟨_,_,done⟩ := bind_ok ok
  exact validate_cache done

def table (e : TypeEnv) := {valueTypes e with layouts := e.layouts}

theorem Constructed.same (h : Constructed b) (eq : table a = table b) : Constructed a := by
  change Constructed (table a)
  rw [eq]
  exact h

theorem supplied (h : Starts units imp provider ext params env) :
    ∃ source, Elaboration.environment units imp = .ok source ∧ table env = table source := by
  obtain ⟨base,p,plans,source,host,enter⟩ := h
  have same := provider_common host
  obtain ⟨ls,rfl⟩ := imported enter
  refine ⟨base,source,?_⟩
  change table (common p) = table (common base)
  rw [same]

theorem retained (ph : Phases units ext pub env raw marked out) : table out.types = table env := by
  have fresh : table marked.types = table env := by
    change table (erase marked.types) = table (erase env)
    rw [grants ph.checked,post ph.prepared]
  rcases ph.owners with rfl|⟨m,run,eq⟩
  · exact fresh
  rw [eq]
  unfold Ownership.Signatures.resolved at run
  obtain ⟨_,_,run⟩ := bind_ok run
  cases Except.ok.inj run
  exact fresh

theorem entering (h : Starts units imp provider ext params env) : Constructed env := by
  obtain ⟨_,read,eq⟩ := supplied h
  exact (environment_cache read).same eq

theorem accepted (ph : Phases units ext pub env raw marked out) (h : Constructed env) : Constructed out.types :=
  h.same (retained ph)

open Environment.Declarations (compute groups populate)

theorem pipeline_values (h : Pipeline.checkUnits units imp provider pub ext one refusal params = .ok out) :
    valueTypes out.checked.types = valueTypes (populate imp (groups units)) := by
  obtain ⟨e,_,_,seed,ph⟩ := pipeline_phases h
  obtain ⟨base,source,same⟩ := supplied seed
  have read := Environment.Declarations.environment source
  unfold compute at read
  dsimp only at read
  cases hit : layoutValues (populate imp (groups units)) <;> rw [hit] at read
  · cases read
  change valueTypes (table out.checked.types) = _
  rw [retained ph,same]
  change valueTypes (erase base) = _
  rw [←Except.ok.inj read]
  rfl

theorem pipeline_cache (h : Pipeline.checkUnits units imp provider pub ext one refusal params = .ok out) :
    Constructed out.checked.types := by
  obtain ⟨e,_,_,seed,ph⟩ := pipeline_phases h
  exact accepted ph (entering seed)

theorem frontend_cache (h : Frontend.admit graph provider opts = .ok front) (ordinary : front.operations = none) :
    Constructed front.checked.types := by
  obtain ⟨_,_,run⟩ := (invocation h ordinary).run
  exact pipeline_cache run

end ViveProofs.Surface.Layout.Order
