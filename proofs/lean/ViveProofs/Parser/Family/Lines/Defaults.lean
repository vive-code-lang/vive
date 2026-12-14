-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Named
import ViveProofs.Parser.Family.Lines.Bindings

/-! Defaults use the preceding parameters' final spellings, including
    private capture names. Each marked substitution preserves one row. -/
namespace ViveProofs.Parser.Family.Lines
open Vive.Surface.Frame
open DeclarationFamily (Operand Use)

def Omitted (u : Use) := ∀ x ∈ u.omitted, Single x.2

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

theorem preceding {name : String} (h : Environment e) : Environment (DeclarationFamily.preceding f e name) :=
  List.foldlRecOn (motive := Environment) _ _ h (fun _ prev _ _ => prev.erase _)

theorem completed (h : Environment u.bindings) (srcs : Omitted u) :
    Environment u.completed.bindings := by
  unfold Use.completed DeclarationFamily.scopedArguments
  dsimp only
  apply List.foldlRecOn (motive := fun args : Substitution.Bindings × LocalKeys => Environment args.1)
  · exact h
  rintro ⟨bindings,keys⟩ prev ⟨name,src⟩ mem
  dsimp only
  exact prev.insert _ (default_single keys _ (srcs _ mem) (preceding prev))

theorem bound_single {name : String} {args : List Operand} (all : Written (args.map Operand.text)) :
    let u := DeclarationFamily.bound name family args origin
    Environment u.bindings ∧ Omitted u := by
  let u := DeclarationFamily.bound name family args origin
  have srcs : Omitted u := by
    intro x mem
    simp only [u,DeclarationFamily.bound] at mem
    obtain ⟨v,have_,eq⟩ := List.mem_filterMap.mp mem
    split at eq
    · cases eq
      exact all _ (List.mem_map.mpr ⟨v,have_,rfl⟩)
    · contradiction
  let raw := {u with
    bindings := Std.HashMap.ofList (args.map fun (x : Operand) => (x.key,x.text))
    keys := DeclarationFamily.forwarded origin args}
  have safe : Environment raw.bindings := by
    simpa only [raw,List.zip_map'] using environment (args.map (·.key)) all
  refine ⟨?_,srcs⟩
  change Environment (if family.statements then (raw.bindings,raw.keys)
    else DeclarationFamily.scopedArguments raw).1
  split
  · exact safe
  · exact completed safe (show Omitted raw from srcs)

end ViveProofs.Parser.Family.Lines
