-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Environment
import Vive.Core.Typing.Substitution

/-! A nominal field's free variables are among its record parameters.
    Substituting an instance into its projected type therefore gives the
    field of the instantiated record, even when that type is borrowed. -/
namespace Vive.Core.Typing

def Composes (params : List String) (t : Ty) := ∀ (args : List Ty), args.length = params.length →
  ∀ bs, t.subst (params.zip (args.map (·.subst bs))) = (t.subst (params.zip args)).subst bs

private theorem bound (hit : name ∈ ps) : Composes ps (.var name) := by
  intro args size bs
  induction ps generalizing args with
  | nil => simp at hit
  | cons p ps ih =>
    cases args with
    | nil => simp at size
    | cons a args =>
      by_cases same : name = p
      · subst p; simp [Ty.subst]
      have miss : (name == p) = false := by simpa using same
      simpa [Ty.subst,List.lookup,miss] using ih ((List.mem_cons.mp hit).resolve_left same) args (by simpa using size)

theorem Formed.composes (h : Formed readRecord ps scope t) : Composes ps t := by
  intro args size bs
  induction h <;> simp only [Ty.subst,Ty.withInner]
  case var n known => simpa [Ty.subst] using bound known args size bs
  case named known arity host methods anchored args ih =>
    rw [List.map_map]
    congr 1
    exact List.map_congr_left ih
  all_goals congr 1

theorem SlotType.composes (h : SlotType rs ps t) : Composes ps t := by
  unfold SlotType at h
  split at h <;> first | exact Formed.composes h | skip
  all_goals
    intro args size bs
    simp only [Ty.subst] <;> rw [Formed.composes h args size bs]

theorem FieldType.composes (h : FieldType rs r f) : Composes r.params f.ty := by
  simp only [FieldType] at h
  repeat' first
    | exact SlotType.composes h.2
    | exact SlotType.composes h
    | exact Formed.composes h.1
    | split at h

def FieldsTyped (rs : List Record) (r : Record) := ∀ f ∈ r.fields, FieldType rs r f

theorem FieldsTyped.fields_subst (typed : FieldsTyped rs r) (args : List Ty) (size : args.length = r.params.length)
    (bs : List (String × Ty)) :
    r.fieldsAt (args.map (·.subst bs)) = (r.fieldsAt args).map (fun f => {f with ty := f.ty.subst bs}) := by
  simp only [Record.fieldsAt,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro field mem
  rw [(typed field mem).composes args size bs]

theorem Env.projectField_subst {g : Env} (records : ∀ n r, g.record n = some r → FieldsTyped g.records r)
    (typed : SlotType g.records ps parent) (read : g.projectField parent index = some child)
    (bs : List (String × Ty)) : g.projectField (parent.subst bs) index = some (child.subst bs) := by
  cases parent <;> try contradiction
  case named n ts =>
    change Formed g.record ps true (.named n ts) at typed
    cases typed with
    | named known arity _ _ _ _ =>
      have record := records _ _ known
      simp only [Env.projectField,known,Ty.subst] at read ⊢
      simp only [bind,Option.bind] at read ⊢
      split at read <;> try contradiction
      rename_i f hit
      rw [record.fields_subst ts arity bs,List.getElem?_map,hit]
      simp only [Option.map] at read ⊢
      split at read <;> try contradiction
      rename_i guard_
      cases read
      rw [guard_]; rfl

end Vive.Core.Typing
