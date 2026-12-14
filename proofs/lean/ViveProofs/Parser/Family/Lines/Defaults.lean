-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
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
/-- Default operands use the statement's private keys during substitution. -/
theorem default_spelling (src : String) (env : Substitution.Bindings) (keys : LocalKeys) (family : DeclarationFamily) :
    (DeclarationFamily.markedDefault src env keys family).1 = String.mk
      ((parts env src.toList .bare (family.statement?.map fun _ => {source:=src,keys})).flatMap Segment.output) := by
  unfold DeclarationFamily.markedDefault DeclarationFamily.markedText
  dsimp only
  rw [scan_eq]
  apply String.ext
  exact fold_text _ _

theorem marking (src : String) (env : Substitution.Bindings) (keys : LocalKeys) (family : DeclarationFamily)
    (decl : family.statements = false) :
    (DeclarationFamily.markedDefault src env keys family).1 = Substitution.text src env := by
  simp [DeclarationFamily.markedDefault,DeclarationFamily.markedText,DeclarationFamily.statement?,decl,Substitution.text]

theorem default_single (keys : LocalKeys) (family : DeclarationFamily) (clean : Single src) (scope : Environment env) :
    Single (DeclarationFamily.markedDefault src env keys family).1 := scanned _ clean scope

private theorem suffix_keys (ps : List TemplateFormal) (name : String) :
    (ps.drop (ps.findIdx (·.key == name))).map TemplateFormal.key =
      (ps.map TemplateFormal.key).dropWhile (· != name) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    cases eq : (p.key == name) <;> simp [List.findIdx_cons,eq,bne]
    simpa [bne] using ih

private theorem after_keys (ps : Array TemplateFormal) (name : String) :
    (ps.extract (ps.findIdx (·.key == name)) ps.size).toList.map TemplateFormal.key =
      (ps.map TemplateFormal.key).toList.dropWhile (· != name) := by
  rw [Array.toList_extract, List.extract, ←Array.length_toList, ←List.length_drop, List.take_length]
  cases ps with
  | mk xs => simpa using suffix_keys xs name

/-- A default sees the same bindings after removing the locals and
    the suffix that starts at its own formal position. -/
theorem preceding_scope (f : DeclarationFamily) (env : Substitution.Bindings) (name : String) :
    DeclarationFamily.preceding f env name =
      (f.locals.keys.toList ++ f.names.toList.dropWhile (· != name)).foldl (·.erase ·) env := by
  unfold DeclarationFamily.preceding
  dsimp only
  rw [Array.foldl, Array.foldlM_start_stop, ←Array.foldlM_toList, ←List.foldl_eq_foldlM, ←Array.foldl_toList]
  rw [List.foldl_append, DeclarationFamily.names, ←after_keys, List.foldl_map]
  rfl

theorem preceding {name : String} (h : Environment e) : Environment (DeclarationFamily.preceding f e name) := by
  rw [preceding_scope]
  exact List.foldlRecOn (motive := Environment) _ _ h (fun _ prev _ _ => prev.erase _)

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

private theorem named {k : String} (env : Environment e) : Single e[k]! := by
  rw [Std.HashMap.getElem!_eq_getD_default,Std.HashMap.getD_eq_getD_getElem?]
  cases at_ : e[k]? with
  | some v => exact env _ _ at_
  | none => exact (by decide : Single "")

theorem completed (env : Environment u.bindings) (sources : Omitted u) (values : Saved u) :
    Environment u.completed.bindings ∧ Saved u.completed := by
  let visible := u.omitted.head?.elim u.bindings (DeclarationFamily.preceding u.family u.bindings ·.key)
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
      have line := default_single s.keys u.family (sources arg mem) seen
      unfold DefaultScope.fill
      generalize DeclarationFamily.markedDefault arg.source s.visible s.keys u.family = v at *
      rcases v with ⟨text,roles⟩
      cases arg.captureIndex?
      · exact ⟨current.insert _ line,seen.insert _ line,saved⟩
      · exact ⟨current,seen.insert _ (named current),replace saved line⟩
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
  let raw := initial name family args origin
  have srcs : Omitted raw := omitted_single all
  have saved : Saved raw := captured_single all
  have safe : Environment raw.bindings := by
    simpa only [raw,initial,List.zip_map'] using environment (args.map (·.key)) all
  rw [bound_parts]
  split
  · exact ⟨safe,srcs,saved⟩
  · have done := completed safe srcs saved
    exact ⟨done.1,srcs,done.2⟩

end ViveProofs.Parser.Family.Lines
