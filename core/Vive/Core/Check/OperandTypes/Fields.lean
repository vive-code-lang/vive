-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.FieldLookup.Proof
import Vive.Core.Check.OperandTypes
import Vive.Core.Check.Nominals
import Vive.Core.FieldProjection

/-! Record field numbers selected under the caller's visibility policy are
    valid in the allocated context. Paths store their indices innermost first. -/
namespace Vive.Core.Check.OperandScope
open Result
variable {g : Typing.Env}

theorem indexedField {fs : List Field} (index : fs.findIdx? (·.name == name) = some i) :
    ∃ f, fs[i]? = some f ∧ f.name = name := by
  have hit := List.of_findIdx?_eq_some index
  cases eq : fs[i]? <;> simp [eq] at hit
  exact ⟨_,rfl,hit⟩

theorem field (lookup : SameLookup rs g.records) (origin : caller = g.caller.layoutSite) :
    Ensures (fun (j,t) => g.projectField ty j = some t) (FieldProjection.field rs caller ty name) := by
  unfold FieldProjection.field
  rw [origin,lookup]
  repeat' first | exact ensures_throw _ | (split <;> try simp only [pure_bind])
  rename_i _ r found plain _ visible _ selected hit
  rw [Record.fieldType?_eq] at hit
  obtain ⟨j,index,rfl⟩ := Option.map_eq_some'.mp hit
  obtain ⟨_,exists_,name_⟩ := indexedField index
  apply (ensures_pure _).mpr
  simp [Typing.Env.projectField,Typing.Env.record,found,exists_,guard,List.isEmpty_iff.mp plain,name_,visible,getElem!_def]

private theorem path (lookup : SameLookup rs g.records) (origin : caller = g.caller.layoutSite)
    (names : List String) (indices : List Nat) (base ty : Ty)
    (prior : indices.reverse.foldlM g.projectField base = some ty) :
    Ensures (fun (js,t) => js.reverse.foldlM g.projectField base = some t) (names.foldlM (init := (indices,ty)) fun (js,t) n => do
      let (j,child) ← FieldProjection.field rs caller t n
      return (j::js,child)) := by
  induction names generalizing indices ty with
  | nil => exact (ensures_pure _).mpr prior
  | cons x xs ih =>
    rw [List.foldlM_cons]
    simp only [bind_assoc,pure_bind]
    apply through (field lookup origin)
    rintro ⟨j,t⟩ child
    apply ih
    simp [List.foldlM_append,prior,child]

private theorem existsSlot (hi : i < g.slots.size) : g.slots[i]? = some (g.slot i) := by
  simp [Typing.Env.slot,hi]

theorem direct (hi : i < g.slots.size) : g.project i {} = some (g.ty i) := by
  simp [Typing.Env.project,existsSlot hi,Typing.Env.ty,guard]

theorem indirect (hi : i < g.slots.size) (ty : g.ty i = .ref elem) :
    g.project i ⟨true,fields⟩ = fields.reverse.foldlM g.projectField elem := by
  unfold Typing.Env.ty at ty
  simp [Typing.Env.project,existsSlot hi,ty,Ty.referent,guard]

theorem projected (lookup : SameLookup rs g.records) (origin : caller = g.caller.layoutSite) (hi : i < g.slots.size) :
    Ensures (fun (q,t) => g.project i q = some t) (FieldProjection.resolve rs caller (g.ty i) names) := by
  unfold FieldProjection.resolve
  split
  rename_i ind t eq
  split at eq <;> cases eq
  · rename_i t _ eq
    apply through (path lookup origin names [] t t rfl)
    rintro ⟨js,ty⟩ done
    apply (ensures_pure _).mpr
    simpa only [indirect hi eq] using done
  apply through (path lookup origin names [] (g.ty i) (g.ty i) rfl)
  rintro ⟨js,ty⟩ done
  apply (ensures_pure _).mpr
  simpa [Typing.Env.project,existsSlot hi,guard,Typing.Env.ty] using done

theorem readPlace (dst : Typed g i ty) (src : j < g.slots.size) (out : g.project j q = some ty) :
    Typing.HasOperands g (Op.readPlace i j ty q) := by
  obtain ⟨hi,typed_⟩ := dst
  unfold Op.readPlace
  split
  · apply operands
    · simp [Typing.Shape,Typing.Scalar,typed_,out]
    exact ⟨⟨True.intro,hi⟩,src⟩
  rename_i plain
  have eq : q = {} := by
    cases q with | mk indirect fields => cases indirect <;> cases fields <;> first | rfl | contradiction
  rw [eq,direct src] at out
  have same := Option.some.inj out
  split
  · rename_i isWord
    have := eq_of_beq isWord
    exact operands (typed_.trans this) ⟨⟨True.intro,hi⟩,src,same.trans this⟩
  exact operands (typed_.trans same.symm) ⟨⟨True.intro,hi⟩,src⟩

end Vive.Core.Check.OperandScope
