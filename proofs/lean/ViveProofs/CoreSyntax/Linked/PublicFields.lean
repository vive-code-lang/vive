-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Linked.Visibility
import ViveProofs.CoreSyntax.Linked.Physical
import ViveProofs.CoreSyntax.File.Names.Position

/-! Parsed procedure headers supply the lexical field hypothesis
    for visibility automatically. Nominal substitutions affect
    type spellings and preserve these original names and markers. -/
namespace ViveProofs.CoreSyntax.Linked
open Vive.Source (Field Declaration Module)
open Vive.Surface.Frame (TypeNames)
open Schemas.Groups (Fields WellFormed valid_header)

theorem lexical_fields (parsed : Header.Declared ws p) : Fields p.frame := by
  obtain ⟨_,_,⟨_,_,_,frame⟩ | ⟨b,provider,rfl⟩⟩ := parsed
  · exact valid_header frame
  · cases provider <;> rename_i frame <;> exact valid_header frame

theorem bindings {xs : List Field} (valid : ∀ f ∈ xs, WellFormed f) (ty : String → String) :
    ∀ f ∈ xs.map (TypeNames.mapField ty), WellFormed f := by
  intro item mem
  obtain ⟨f,source,rfl⟩ := List.mem_map.mp mem
  have ok := valid _ source
  cases f <;> exact ok

private theorem substituted (env : TypeNames) (sig : d.procedure = some p) (plain : Vive.Frontend.Layouts.protectedRoles d.sourceSlots = []) (valid : Fields p.frame) :
    Canonical (env.declaration d) := by
  intro q has
  refine ⟨?_,?_⟩
  · unfold TypeNames.declaration
    simp only [Id.run,sig,span_eq,pure_bind]
    split <;> exact plain
  unfold TypeNames.declaration at has
  simp only [Id.run,sig,span_eq,pure_bind] at has
  split at has
  · change d.procedure = some q at has
    cases Option.some.inj (sig.symm.trans has)
    exact valid
  · cases Option.some.inj has
    exact bindings valid (env.shadow p.name).slotType

private theorem body (env : TypeNames) (valid : Canonical d) : Canonical (env.coreBody d) := by
  have kept : (env.coreBody d).procedure = d.procedure ∧ (env.coreBody d).sourceSlots = d.sourceSlots := by
    unfold TypeNames.coreBody
    dsimp only
    split
    · exact ⟨rfl,rfl⟩
    · split <;> exact ⟨rfl,rfl⟩
  intro q has
  rw [kept.2]
  exact valid q (kept.1.symm.trans has)

theorem canonical (authored : File.NamedSite types file rows d) : Canonical d := by
  obtain ⟨raw,⟨_,_,_,_,_,_,interval,_⟩,rfl⟩ := authored
  obtain ⟨_,sig,parsed⟩ := interval.declared
  exact body types (substituted types sig (by simp [Vive.Frontend.Layouts.protectedRoles,interval.labels]) (lexical_fields parsed))

theorem procedure_fields (format : File.direct text) (cache : File.Original prepared?)
    (parse : Vive.Source.parseCore text file imports prepared? = .ok m)
    (mem : d ∈ m.declarations.toList) (kind : Physical d.header.words) : Canonical d := by
  obtain ⟨_,_,_,spec⟩ := File.procedure_named format cache parse mem kind.block
  exact canonical spec

theorem declarations_imported (run : Vive.Frontend.declarations modules = .ok out)
    (format : File.direct text) (cache : File.Original prepared?)
    (parse : Vive.Source.parseCore text file imports prepared? = .ok m) (module_ : m ∈ modules)
    (mem : d ∈ m.declarations.toList) (kind : Physical d.header.words) :
    ∃ v, ∃ p ∈ out.program.procs, Nonempty (Worker v m d p) ∧ ForeignFields modules (m.file.getD "") v p := by
  obtain ⟨v,every⟩ := declarations_visible run
  exact ⟨v,every _ module_ _ mem kind (procedure_fields format cache parse mem kind)⟩

end ViveProofs.CoreSyntax.Linked
