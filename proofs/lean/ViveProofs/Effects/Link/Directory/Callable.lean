-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Link.Directory.Refs
import ViveProofs.Effects.Api.Edits.Written
import ViveProofs.Surface.Rewrite.Arrays

/-! The parameters, result and authority of a renamed
    procedure follow from its header and lexical bindings.
    Frame declarations retain their physical result spelling
    under the same name mapping. -/
namespace ViveProofs.Effects.Link.Directory
open Vive.Surface
open Vive.Surface.Resolve

open Api.Edits (Form Parameter form parameter)
open Environment.Declarations (syntaxType)
open Vive.Core.Result (bind_ok)
open ViveProofs.Surface.Rewrite (mapM_ok)

def param (key : Ty → Ty) (p : Parameter) : Parameter := (p.1,p.2.map key)

def retype (key : Ty → Ty) (f : Form) : Form :=
  {f with params := f.params.map (param key), result := f.result.map key}

def expected (g : ModuleGraph) (u : UnitSource) (f : FunctionDecl) :=
  if qualified g then retype (inside g u f.typeParameters) (form f) else form f

def framed (f : FunctionDecl) := f.body matches .framed ..

private def input (names : Resolve.Names) (s : Scope) (ps : Array Token) (p : ParamDecl) : Except String ParamDecl := do
  return {p with type := ← p.type.mapM (scopedTypeRef names s ps)}

private theorem argument (binders : Matches s u) (read : input (Names.collect g) s ps p = .ok r) :
    parameter r = param (inside g u ps) (parameter p) := by
  obtain ⟨_,hit,ok⟩ := bind_ok read
  cases Except.ok.inj ok
  unfold parameter param
  dsimp only
  rw [type_slot binders hit]

private theorem inputs (binders : Matches s u) {args : Array ParamDecl}
    (read : args.mapM (input (Names.collect g) s ps) = .ok out) :
    out.toList.map parameter = (args.toList.map parameter).map (param (inside g u ps)) := by
  rw [List.map_map,←Array.toList_map,←Array.toList_map]
  congr 1
  exact ((mapM_ok ..).mp read |>.map_eq fun _ _ ok => (argument binders ok).symm).symm

private theorem heading {f r : FunctionDecl} (binders : Matches s u)
    (ins : f.params.mapM (input (Names.collect g) s f.typeParameters) = .ok r.params)
    (result : f.result.mapM (scopedTypeRef (Names.collect g) s f.typeParameters) = .ok r.result)
    (bound : r.effects = f.effects) :
    form r = retype (inside g u f.typeParameters) (form f) := by
  unfold form retype
  dsimp only
  rw [type_slot binders result,inputs binders ins,bound]

theorem declared (binders : Matches s u) (found : d.value = .function f)
    (read : declaration (Names.collect g) s d = .ok out) :
    ∃ r, out.value = .function r ∧ form r = retype (inside g u f.typeParameters) (form f) ∧ framed r = framed f := by
  unfold declaration at read
  dsimp only at read
  rw [found] at read
  dsimp only at read
  obtain ⟨ps,ins,built⟩ := bind_ok read
  cases body : f.body <;> rw [body] at built
  all_goals
    repeat' first
      | simp only [pure_bind] at built
      | obtain ⟨_,step,built⟩ := bind_ok built
      | split at built
      | contradiction
    cases Except.ok.inj built
    exact ⟨_,rfl,heading binders ins (by assumption) rfl,by simp [framed,body]⟩

theorem renamed (unique : Distinct g) (mem : u ∈ g.modules) (fn : d.value = .function f)
    (ok : Symbols.rename g u d = .ok out) :
    ∃ r, out.value = .function r ∧ form r = expected g u f ∧ framed r = framed f := by
  unfold Symbols.rename at ok
  dsimp only at ok
  rw [qualify] at ok
  unfold expected
  split
  · rw [if_pos (by assumption)] at ok
    exact declared (selected_unit unique mem) fn ok
  rw [if_neg (by assumption)] at ok
  cases ok
  exact ⟨f,fn,rfl,rfl⟩

end ViveProofs.Effects.Link.Directory
