-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Fragment
import ViveProofs.Parser.Family.Named.Call
import ViveProofs.Parser.Family.Lines.Bindings

/-! Defaults use the preceding parameters' final spellings, including
    private capture names. Each marked substitution preserves one row. -/
namespace ViveProofs.Parser.Family.Lines
open Vive.Surface.Frame
open DeclarationFamily (Capture DefaultScope Operand Use bound)
open Declared (initial omittedInputs bound_parts)

def Omitted (u : Use) := ∀ x ∈ u.omitted, Single x.source

theorem Omitted.scoped (h : Omitted u) : Omitted (u.scoped n active) := by
  unfold Omitted DeclarationFamily.Use.scoped
  dsimp only
  split <;> exact h

open Diagnostics.Substitution in
/-- Default operands see the keys of inputs available at the parameter. -/
theorem default_spelling (src : String) (env : Substitution.Bindings) (keys : LocalKeys) (family : DeclarationFamily) :
    (DeclarationFamily.markedText src env keys family .default).1 = String.mk
      ((parts env src.toList .bare (family.statement?.map fun _ =>
        {source := src, keys := keys.filter fun key _ => env.contains key})).flatMap Segment.output) := by
  unfold DeclarationFamily.markedText
  dsimp only
  rw [scan_eq]
  apply String.ext
  exact fold_text _ _

theorem marking (src : String) (env : Substitution.Bindings) (keys : LocalKeys) (family : DeclarationFamily)
    (decl : family.statements = false) :
    (DeclarationFamily.markedText src env keys family .default).1 = Substitution.text src env := by
  simp [DeclarationFamily.markedText,DeclarationFamily.statement?,decl,Substitution.text]

theorem marked_single (keys : LocalKeys) (family : DeclarationFamily) (role : RowRole)
    (clean : Single src) (scope : Environment env) :
    Single (DeclarationFamily.markedText src env keys family role).1 := scanned _ clean scope

open Std (HashMap)

/-- Only the preceding lexical slots are visible to a default. -/
theorem preceding_scope (f : DeclarationFamily) (env : Substitution.Bindings) (name k : String) :
    let earlier := f.parameters.toList.take (f.parameters.findIdx (·.key == name))
    (DeclarationFamily.preceding f env name)[k]? =
      if earlier.any (·.key == k) then some env[k]! else none := by
  have rule (xs : List TemplateFormal) (base : Substitution.Bindings) :
      (xs.foldl (fun e x => e.insert x.key env[x.key]!) base)[k]? =
        if xs.any (·.key == k) then some env[k]! else base[k]? := by
    induction xs generalizing base with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldl_cons,ih,List.any_cons,HashMap.getElem?_insert]
      by_cases name : x.key = k <;> simp [name]
  dsimp only [DeclarationFamily.preceding]
  rw [Array.foldl,Array.foldlM_start_stop,←Array.foldlM_toList,←List.foldl_eq_foldlM,
    Array.toList_extract,List.extract,List.drop_zero,Nat.sub_zero]
  simpa [Id.run] using rule (f.parameters.toList.take (f.parameters.findIdx (·.key == name)))
    (Std.HashMap.emptyWithCapacity (f.parameters.findIdx (·.key == name)))

def Captures (vs : Array Capture) :=
  ∀ v ∈ vs.toList, ∀ text roles, v.supplied? = some (text,roles) → Single text

abbrev Saved (u : Use) := Captures u.values

private theorem replace (valid : Captures vs) (clean : Single text) :
    Captures (vs.modify i fun v => {v with supplied? := some (text,marks)}) := by
  intro v mem src roles got
  rw [Array.toList_modify] at mem
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem mem
  rw [List.getElem_modify] at got
  split at got
  · cases Option.some.inj got
    exact clean
  · exact valid _ (List.getElem_mem _) _ _ got

theorem Environment.named {k : String} (env : Environment e) : Single e[k]! := by
  rw [Std.HashMap.getElem!_eq_getD_default,Std.HashMap.getD_eq_getD_getElem?]
  cases at_ : e[k]? with
  | some v => exact env _ _ at_
  | none => exact (by decide : Single "")

theorem preceding {name : String} (h : Environment e) :
    Environment (DeclarationFamily.preceding f e name) := by
  intro k v eq
  rw [preceding_scope] at eq
  split at eq
  · cases Option.some.inj eq
    exact h.named
  · cases eq

theorem completed (env : Environment u.bindings) (sources : Omitted u) (values : Saved u) :
    Environment u.completed.bindings ∧ Saved u.completed := by
  let visible := u.omitted.head?.elim u.bindings (fun d => DeclarationFamily.preceding u.family u.bindings d.key)
  let start : DeclarationFamily.DefaultScope := ⟨u.bindings,u.keys,u.values,visible⟩
  let valid := fun s : DeclarationFamily.DefaultScope => Environment s.bindings ∧ Environment s.visible ∧ Captures s.values
  have h : valid (u.omitted.foldl (DefaultScope.fill u.family) start) := by
    apply List.foldlRecOn (motive := valid)
    · refine ⟨env,?_,values⟩
      dsimp only [start,visible]
      cases u.omitted.head?
      · exact env
      · exact preceding env
    · rintro s ⟨current,seen,saved⟩ arg mem
      have line := marked_single s.keys u.family .default (sources arg mem) seen
      unfold DefaultScope.fill
      generalize DeclarationFamily.markedText arg.source s.visible s.keys u.family .default = v at *
      rcases v with ⟨text,roles⟩
      cases arg.captureIndex?
      · exact ⟨current.insert _ line,seen.insert _ line,saved⟩
      · exact ⟨current,seen.insert _ current.named,replace saved line⟩
  exact ⟨h.1,h.2.2⟩

private theorem omitted_single (all : Written (args.map Operand.text)) :
    ∀ d ∈ omittedInputs n args, Single d.source := by
  induction args generalizing n with
  | nil => simp [omittedInputs]
  | cons a args ih =>
    obtain ⟨first,tail⟩ := List.forall_mem_cons.mp all
    rw [omittedInputs]
    split
    · exact List.forall_mem_cons.mpr ⟨first,ih tail⟩
    · exact ih tail

private theorem captured_single {xs : List Operand} (all : Written (xs.map Operand.text)) :
    Captures (xs.filterMap Operand.capture?).toArray := by
  intro v mem text roles got
  rw [List.toList_toArray] at mem
  obtain ⟨x,member,hit⟩ := List.mem_filterMap.mp mem
  unfold Operand.capture? at hit
  split at hit
  · cases hit
    cases q : x.supplied? <;> simp [q] at got
    rw [←got.1]
    exact all _ (List.mem_map.mpr ⟨x,member,rfl⟩)
  · contradiction

theorem bound_single {name : String} {args : List Operand} (all : Written (args.map Operand.text)) :
    let u := bound name family args origin
    Environment u.bindings ∧ Omitted u ∧ Saved u := by
  let chosen := Vive.Surface.Frame.DeclarationFamily.inputs family args
  have all : Written (chosen.map Operand.text) := by simpa only [chosen,Declared.input_text] using all
  let raw := initial name family chosen origin
  have srcs : Omitted raw := omitted_single all
  have saved : Saved raw := captured_single all
  have safe : Environment raw.bindings := by
    simpa only [raw,initial,List.zip_map'] using environment (chosen.map (·.key)) all
  rw [bound_parts]
  split
  · exact ⟨safe,srcs,saved⟩
  · have done := completed safe srcs saved
    exact ⟨done.1,srcs,done.2⟩

end ViveProofs.Parser.Family.Lines
