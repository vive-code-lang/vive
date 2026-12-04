-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Link.Directory.Callable
import ViveProofs.Effects.Link.Directory.Fields

/-! Each linked declaration contributes the value schema and
    physical frame name computed from its source directory. -/
namespace ViveProofs.Effects.Link.Directory
open Vive.Surface
open Vive.Surface.Resolve

open Environment.Declarations (Value value physical)
open Api.Edits (form Form)
open Vive.Core.Result (bind_ok)

def stored (g : ModuleGraph) (u : UnitSource) (d : Decl) := if qualified g then (value d).map (relabel g u) else value d

def frameName (sig : Form) :=
  match sig.result with | some (.named n) => some n | _ => none

def requirement (get : FunctionDecl → Form) (d : Decl) :=
  match d.value with | .function f => if framed f then frameName (get f) else none | _ => none

theorem required (d) : physical d = requirement form d := by
  unfold physical requirement framed
  cases d.value <;> try rfl
  rename_i f
  rcases f with ⟨ts,ps,result,eff,exits,body,bspan,impl⟩
  cases result
  · cases body <;> rfl
  rename_i ty
  cases ty <;> cases body <;> rfl

def word (g : ModuleGraph) (u : UnitSource) := requirement (expected g u)

def Schema (g : ModuleGraph) (u : UnitSource) (d out : Decl) :=
  value out = stored g u d ∧ physical out = word g u d

private theorem qualified_schema (binders : Matches s u) (q : qualified g)
    (read : declaration (Names.collect g) s d = .ok out) : Schema g u d out := by
  unfold Schema stored
  rw [if_pos q,required]
  cases val : d.value
  case function f =>
    obtain ⟨r,shape,desc,body⟩ := declared binders val read
    simp [value,requirement,word,val,shape,desc,body,expected,q]
  all_goals
    unfold declaration at read
    dsimp only at read
    rw [val] at read
    dsimp only at read
    repeat' first | simp only [pure_bind] at read | obtain ⟨_,next,read⟩ := bind_ok read | contradiction
  all_goals
    cases Except.ok.inj read
    simp only [value,word,requirement,val,relabel,isType,Option.map_some,Option.map_none,key,binders.unit,and_true]
  case record fs =>
    congr 2
    exact fields binders (by assumption)
  case sum vs =>
    congr 2
    exact variants binders (by assumption)
  case resource cleanup =>
    congr 2
    exact finalizer binders (by assumption)
  all_goals rfl

theorem schema (unique : Distinct g) (mem : u ∈ g.modules) (ok : Symbols.rename g u d = .ok out) : Schema g u d out := by
  unfold Symbols.rename at ok
  dsimp only at ok
  rw [qualify] at ok
  split at ok <;> rename_i h
  · exact qualified_schema (selected_unit unique mem) h ok
  cases ok
  have ident : expected g u = form := by funext f; unfold expected; rw [if_neg h]
  unfold Schema stored word
  rw [if_neg h,ident,required]
  exact ⟨rfl,rfl⟩

end ViveProofs.Effects.Link.Directory
