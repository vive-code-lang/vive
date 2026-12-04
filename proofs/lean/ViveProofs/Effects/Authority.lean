-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Frontend

/-! S-EFFECT-001 on the returned ordinary module. The authority judgment
    uses source declarations, the resolved call graph and the signature
    table for external names. -/
namespace ViveProofs.Effects
open Vive.Surface

def NeedsSpawn (m : CheckedModule) (name : String) := SourceRequired m.types m name

structure CheckedEffects (units : Array (String × ParsedModule)) (exports : Names) (m : CheckedModule) : Prop where
  order : Generation.InOrder (Elaboration.workList units) m.functions
  derivation : ∀ f ∈ m.functions, ∃ g row, bodyView g = bodyView f ∧ Generation.Derivation row g
  covered : ∀ f ∈ m.functions, Generation.CallsCovered f
  authority : ∀ f ∈ m.functions, "spawn" ∈ f.effects ↔ NeedsSpawn m f.decl.name.text
  limits : ∀ f ∈ m.functions, Limited f → ¬UsesSpawn m.types m f
  bounds : ∀ f ∈ m.functions, Bounded exports f → ("spawn" ∈ f.effects ↔ Declared f)

theorem requirement (made : Elaboration.checkPrepared units env ext pub = .ok raw)
    (checked : Vive.Surface.Effects.check raw pub = .ok done_) (views : Same done_ out) (n : String) :
    SourceRequired env raw n ↔ NeedsSpawn out n := by
  have graph := (admitted_bodies checked).trans views.bodies
  have same (name : String) (apart : Absent out name) : env.signatures[name]? = out.types.signatures[name]? := by
    have missing := graph.symm.absent apart
    rw [←views.signatures,reported_external checked missing,incoming made missing]
  exact graph.required.trans (external_agreement env out.types out same)

theorem Admits.signature_required (h : Admits units ext pub out) (slot : out.types.signatures[n]? = some sig) :
    "spawn" ∈ sig.effects ↔ NeedsSpawn out n := by
  obtain ⟨_,_,_,made,checked,_,view⟩ := h
  rw [←view.signatures] at slot
  rw [signature checked slot,required_lexical made]
  exact requirement made checked view n

theorem Admits.source (a : Admits units ext pub out) : CheckedEffects units pub out := by
  have bounds (f : CheckedFunction) (h : f ∈ out.functions) (b : Bounded pub f) := a.bound h b
  obtain ⟨env,raw,_,made,checked,_,views⟩ := a
  have graph := (admitted_bodies checked).trans views.bodies
  have group := (Generation.check_prepared made).1
  have path (n) : SourceRequired env raw n ↔ SourceRequired out.types out n :=
    requirement made checked views n
  refine ⟨?_,?_,?_,?_,?_,bounds⟩
  · unfold Generation.InOrder
    rw [←graph.locations]
    exact group.order
  · intro f mem
    obtain ⟨g,member,eq⟩ := graph.symm.member mem
    obtain ⟨row,origin⟩ := (group.seeded g member).derivation
    exact ⟨g,row,eq,origin⟩
  · exact fun _ h => graph.covered (fun f mem => (group.seeded f mem).covered) h
  · intro f h
    obtain ⟨before,orig,source,effect⟩ := views.member h
    rw [←effect,functions checked orig,required_lexical made,(body_fields source).1]
    exact path _
  · intro f h limit uses
    obtain ⟨g,member,eq⟩ := graph.symm.member h
    obtain ⟨decl,calls⟩ := body_fields eq
    have valid := (check_lexical made).mp (by rw [checked]; rfl) g member
    apply valid.2 (by simpa only [Limited,decl] using limit)
    simpa only [UsesSpawn,Generation.LocalScope,path,decl,calls] using uses

/-- Worker validation operates on the module whose effect rows were just
    published. The final pipeline additionally annotates resident sites. -/
theorem Admits.validation (h : Admits units ext pub out) :
    ∃ checked, Concurrency.validate checked = .ok () ∧ CheckedEffects units pub checked ∧ Same checked out := by
  obtain ⟨env,m,checked,raw,grants,validated,eq⟩ := h
  have stage : Admits units ext pub checked := ⟨env,m,checked,raw,grants,validated,Same.refl checked⟩
  exact ⟨checked,validated,stage.source,eq⟩

/-- The operations frontend supplies an empty table of ordinary value bodies. -/
theorem operations_empty (ok : Frontend.admit graph provider opts = .ok front) (ops : front.operations ≠ none) :
    front.linked.units = #[] ∧ front.checked.functions = #[] := by
  unfold Frontend.admit at ok
  repeat' first
    | (cases Except.ok.inj ok; first | contradiction | exact ⟨rfl,rfl⟩)
    | obtain ⟨_,_,ok⟩ := Vive.Core.Result.bind_ok ok
    | split at ok

theorem ordinary_of_member (ok : Frontend.admit graph provider opts = .ok front) (member : f ∈ front.checked.functions) :
    front.operations = none := by
  by_cases ops : front.operations = none
  · exact ops
  simp [(operations_empty ok ops).2] at member

/-- This judgment mentions only the linked source and the module returned
    by the frontend. It includes every originally public bound. -/
theorem frontend_effects (ok : Frontend.admit graph provider opts = .ok front) :
    CheckedEffects front.linked.units front.linked.publicDeclarations front.checked := by
  by_cases ordinary : front.operations = none
  · exact (ordinary_frontend ok ordinary).source
  obtain ⟨units,rows⟩ := operations_empty ok ordinary
  constructor <;> simp [Generation.InOrder,Elaboration.workList,units,rows]

/-- Recover the exact successful solver run for a returned declaration, including
    a newly instantiated template. The source path identifies the unit checked. -/
theorem CheckedEffects.inferred (h : CheckedEffects units pub m) (mem : f ∈ m.functions) : Generation.InferredFrom f := by
  obtain ⟨g,row,same,origin⟩ := h.derivation f mem
  change Generation.InferredFrom (bodyView f)
  rw [←same]
  exact origin.inferred

/-- A procedure target selected at any typed site contributes its
    transitive requirement to the calling function. -/
theorem CheckedEffects.typed_call {k : Generation.Sites.Key} (h : CheckedEffects units pub m) (caller : f ∈ m.functions)
    (call : f.exprs[k]?.map ExprInfo.call = some (some (.procedure target)))
    (required : NeedsSpawn m target) : "spawn" ∈ f.effects := by
  obtain ⟨root,path,reason⟩ := required
  have edge : Calls m f.decl.name.text target := ⟨f,caller,rfl,h.covered f caller k target call⟩
  exact (h.authority f caller).mpr ⟨root,.step edge path,reason⟩

theorem CheckedEffects.pure (h : CheckedEffects units pub m) (caller : f ∈ m.functions)
    (bound : Bounded pub f) (pure : ¬Declared f) : ¬NeedsSpawn m f.decl.name.text :=
  fun required => pure ((h.bounds f caller bound).mp ((h.authority f caller).mpr required))

/-- A public declaration with an omitted or empty bound has no checked
    call path to a lexical task scope or a spawn grant. -/
theorem public_pure (ok : Frontend.admit graph provider opts = .ok front)
    (member : f ∈ front.checked.functions) (original : Visibility.Authored graph f.decl.name.text)
    (pure : ¬Declared f) : ¬NeedsSpawn front.checked f.decl.name.text := by
  have pub := public_declarations ok (ordinary_of_member ok member) original
  exact (frontend_effects ok).pure member (.inr (.inl pub)) pure

end ViveProofs.Effects
