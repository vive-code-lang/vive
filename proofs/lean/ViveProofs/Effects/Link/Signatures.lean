-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Link.Provenance

/-! The declaration, emitted function and environment signature are
    three views of one callable. The initial table uses the located
    bound, and publication writes the inferred requirement there. -/
namespace ViveProofs.Effects.Link
open Vive.Surface
open Elaboration (assemble installSignature)

def contract (row : CheckedFunction) (fn : FunctionDecl) (effects : Array String) : FunctionType :=
  ⟨row.params,row.result,fn.params.map (·.mode),effects⟩

theorem installed (unique : DistinctFunctions m) (hit : row ∈ m.functions) (shape : row.decl.value = .function fn) :
    (assemble env m.functions).types.signatures[row.decl.name.text]? = some (contract row fn (mask fn.effects)) := by
  apply unique.table (take := installSignature) (read := fun s : TypeEnv => s.signatures[row.decl.name.text]?) hit
  · intro s
    simp [installSignature,shape,contract,mask]
  · intro s y apart
    unfold installSignature
    split <;> simp [Std.HashMap.getElem?_insert,apart]

theorem prepared_signature (ok : Elaboration.checkPrepared units env ext pub = .ok m)
    (unique : DistinctFunctions m) (hit : row ∈ m.functions) (shape : row.decl.value = .function fn) :
    m.types.signatures[row.decl.name.text]? = some (contract row fn (mask fn.effects)) := by
  rw [(Generation.check_prepared ok).2]
  exact installed unique hit shape

private theorem contract_eq (eq : bodyView a = bodyView b) : contract a f es = contract b f es := by
  have id := congrArg (fun row => contract row f es) eq
  exact id

private theorem marked (h : Mask es) (yes : "spawn" ∈ es) : es = #["spawn"] := by
  rcases h with e|e
  · simp [e] at yes
  · exact e

private theorem quiet (h : Mask es) (no : "spawn" ∉ es) : es = #[] := by
  rcases h with e|e
  · exact e
  · simp [e] at no

theorem published_signature (ok : Admits units ext pub out) (unique : DistinctFunctions out)
    (hit : row ∈ out.functions) (shape : row.decl.value = .function fn) (form : Mask (mask fn.effects)) :
    out.types.signatures[row.decl.name.text]? = some (contract row fn row.effects) := by
  have final_ := ok.mask hit
  obtain ⟨_,raw,checked,prep,check_,_,same⟩ := ok
  have pair := (admitted_bodies check_).trans same.bodies
  obtain ⟨source,here,view⟩ := pair.symm.member hit
  have decl := (body_fields view).1
  have initial := prepared_signature prep (unique.retain pair.symm) here (decl ▸ shape)
  rw [decl,contract_eq view] at initial
  obtain ⟨f,mem,body,eff⟩ := same.member hit
  have req := functions check_ mem
  rw [(body_fields body).1,eff] at req
  rw [←same.signatures,signatures check_,initial]
  have defined : Defined raw row.decl.name.text := ⟨source,here,by rw [decl]⟩
  by_cases grant : Required raw row.decl.name.text
  · rw [marked final_ (req.mpr grant)]
    simp [updated,grant,defined,contract]
  · have zero := quiet final_ (mt req.mp grant)
    have empty := quiet form (fun yes => grant (.direct (.inl ⟨_,initial,yes⟩)))
    simp [updated,grant,empty,zero]

/-- The environment entry under every checked procedure key contains
    that row's parameter names/types, modes, result, and final effects. -/
theorem restored_signature (load : ModuleGraph.restore c docs = .ok graph)
    (ok : Frontend.admit graph provider opts = .ok front) (mem : row ∈ front.checked.functions)
    (val : row.decl.value = .function fn) :
    front.checked.types.signatures[row.decl.name.text]? = some (contract row fn row.effects) :=
  published_signature (ordinary_frontend ok (ordinary_of_member ok mem)) (restored_distinct load ok)
    mem val (restored_mask load ok mem val)

theorem restored_authority (load : ModuleGraph.restore c docs = .ok graph)
    (ok : Frontend.admit graph provider opts = .ok front) (mem : row ∈ front.checked.functions) :
    ∃ sig, front.checked.types.signatures[row.decl.name.text]? = some sig ∧ sig.effects = row.effects ∧
      (sig.effects = #["spawn"] ↔ NeedsSpawn front.checked row.decl.name.text) := by
  obtain ⟨w,_,_,_,_,decl,_,val⟩ := (frontend_effects ok).inferred mem
  have value : row.decl.value = .function w.function := by rw [decl,val]
  exact ⟨_,restored_signature load ok mem value,rfl,(reported_mask ok mem).1⟩

end ViveProofs.Effects.Link
