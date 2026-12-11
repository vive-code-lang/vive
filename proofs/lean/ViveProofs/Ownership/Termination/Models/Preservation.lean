-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Models.InputTypes

/-!
# Collection representations after a lexical return

A caller may specify a desired representation at each public
position on each exit. The checker infers sufficient input
representations, excludes infinite executions and certifies
the requested facts upon return. The same facts hold at the
corresponding public positions of the compiled procedure.
They include library invariants such as map reachability or
deque head and capacity bounds.
-/
namespace ViveProofs.Ownership.Termination.Models
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical.Owned
open ViveProofs.Expressions.Resources (Meaning Verified CompiledEmits Text)

abbrev Guarantees := Bool → List Requirement

variable {src : Meaning} {post : Guarantees}

structure Preservation (src : Meaning) (name : String) (post : Guarantees) extends Certificate src name where
  preserved : ∀ {σ} policy (oracle : Provider.Oracle σ) args mem host bit out n k,
    Satisfies inputs args → src.produces policy oracle name args mem host bit out n k → Satisfies (post bit) out

/-- The selected source signature identifies which recognized collections
    are publicly live on each exit. -/
def collections (src : Meaning) (name : String) (ok : Bool) :=
  owners (expect src name ((src.program.contracts name).exit ok).active)

def validate (local_ : Relative src (fun _ => True) name) (owned : (src.program.definition name).isSome)
    (pre : List Requirement) (claims : Claims src represented name ⟨shape pre,shape ∘ post⟩) : Preservation src name post :=
  let ready := fun (args : Slots) (ok : Satisfies pre args) =>
    (⟨agreed.mpr ok,fun bad => by simp [bad] at owned⟩ : Input src represented name (shape pre) args)
  ⟨⟨pre,by
    intro σ policy oracle args mem host ok inf
    obtain ⟨_,_,path,called⟩ := local_.external.mp inf
    exact claims.reached owned (ready _ ok) path called⟩,by
    intro σ policy oracle args mem host bit out n k ok result
    exact agreed.mp (claims.emits (ready _ ok) result)⟩

def preservation (src : Meaning) (name : String) (post : Guarantees) : Result (Preservation src name post) := do
  if owned : (src.program.definition name).isSome then
    let ⟨local_⟩ ← Termination.client src name
    let previous := contracts libraryOffer src (checkWorkers src.suppliers)
    for choice in proposals src name false do
      if let .ok ⟨proof⟩ := attempt previous.read name ⟨choice.inputs,shape ∘ post⟩ owned then
        return validate local_ owned choice.inputs proof
  throw s!"{name}: unresolved collection result profile"

def Preservation.original (c : Verified src g name target) (result : Preservation (actual c) name post) :
    Preservation src name post :=
  ⟨transfer c result.toCertificate,by
    intro σ policy oracle args mem host bit out n k ok run
    apply result.preserved policy oracle args mem host bit out n k ok
    unfold Meaning.produces Meaning.supply at run ⊢
    rw [c.providers _ policy oracle] at run
    exact run⟩

def preserved (c : Verified src g name target) (post : Guarantees) : Result (Preservation src name post) :=
  match preservation (actual c) name post with
  | .ok model => .ok (model.original c)
  | .error _ => preservation src name post

theorem Preservation.source (h : Preservation src name post) (read : Text.read t name = .ok src)
    (ok : Satisfies h.inputs args) (run : t.produces policy oracle name args mem host bit out n k) :
    Satisfies (post bit) out := by
  obtain ⟨_,got,result⟩ := run
  cases Except.ok.inj (got.symm.trans read)
  exact h.preserved _ _ _ _ _ _ _ _ _ ok result

theorem Preservation.deployed (c : ViveProofs.Expressions.Resources.Certificate t input name target)
    (proof : Preservation c.meaning name post) (typed : c.accepts args oracle)
    (required : Satisfies (proof.toCertificate.residual (c := c)) args)
    (run : CompiledEmits t.program input name target policy oracle args m host b out n k) :
    Satisfies (post b) out :=
  proof.source c.read ((InputTypes.residual_iff typed.1).mp required) ((c.emits_iff typed).mpr run)

end ViveProofs.Ownership.Termination.Models
