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

theorem entering (h : Starts units imp provider ext params env) : Constructed env := by
  obtain ⟨base,p,plans,source,host,enter⟩ := h
  have e := environment_cache source
  have same := provider_common host
  obtain ⟨ls,rfl⟩ := imported enter
  change Constructed (common p)
  rw [same]
  exact e

theorem accepted (ph : Phases units ext pub env raw marked out) (h : Constructed env) :
    Constructed out.types := by
  have fresh : Constructed marked.types := by
    change Constructed (erase marked.types)
    rw [grants ph.checked,post ph.prepared]
    exact h
  rcases ph.owners with rfl|⟨m,run,eq⟩
  · exact fresh
  rw [eq]
  unfold Ownership.Signatures.resolved at run
  obtain ⟨_,_,run⟩ := bind_ok run
  cases Except.ok.inj run
  exact fresh

theorem pipeline_cache (h : Pipeline.checkUnits units imp provider pub ext one refusal params = .ok out) :
    Constructed out.checked.types := by
  obtain ⟨e,_,_,seed,ph⟩ := pipeline_phases h
  exact accepted ph (entering seed)

theorem frontend_cache (h : Frontend.admit graph provider opts = .ok front) (ordinary : front.operations = none) :
    Constructed front.checked.types := by
  obtain ⟨_,_,run⟩ := (invocation h ordinary).run
  exact pipeline_cache run

end ViveProofs.Surface.Layout.Order
