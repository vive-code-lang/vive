-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Link.Directory.Names
import ViveProofs.Effects.Link.Distinct
import ViveProofs.Effects.Symbols
import ViveProofs.Parser.Capture.Units
import ViveProofs.Text.Qualified

/-! The retrieved resolver scope belongs to the original
    unit when module names are distinct. The qualification
    mode depends on the unit count and exported value kinds. -/
namespace ViveProofs.Effects.Link.Directory
open Vive.Surface
open Vive.Surface.Resolve

abbrev Distinct (g : ModuleGraph) := (Parser.Capture.names g.modules).Nodup

def selectedScope (g : ModuleGraph) (u : UnitSource) := (Names.collect g).modules.get! u.parsed.name.text

theorem selected_unit (unique : Distinct g) (here : u ∈ g.modules) : Matches (selectedScope g u) u := by
  obtain ⟨s,got,name⟩ := Symbols.collected u here
  obtain ⟨mem,_,read⟩ := entries g _ _ got
  have identity := unique_array_key unique mem here name
  unfold selectedScope
  rw [Std.HashMap.get!_eq_getElem!,Std.HashMap.getElem!_eq_get!_getElem?,got]
  exact identity ▸ read

def qualified (g : ModuleGraph) := g.modules.size > 1 || g.modules.any (fun u => u.parsed.declarations.any Symbols.external)

theorem qualify (g : ModuleGraph) : (Names.collect g).qualifiedTypes = qualified g := by
  rw [Bool.eq_iff_iff,Symbols.qualified]
  simp only [qualified,Symbols.exportsTypes,Array.any_eq_true',Bool.or_eq_true,decide_eq_true_eq]

def canonical (g : ModuleGraph) (owner name : String) (type : Bool) :=
  ({ root := g.root, qualifiedTypes := qualified g } : Resolve.Names).canonical owner name type

theorem key (g owner name type) : (Names.collect g).canonical owner name type = canonical g owner name type := by
  unfold canonical Names.canonical
  rw [qualify,Symbols.root]

def locate (u : UnitSource) (text : String) : String × String :=
  match text.splitOn "." with
  | [key] => (u.parsed.name.text,key)
  | [alias,n] => if declares u text then (u.parsed.name.text,text) else ((aliases u).getD alias alias,n)
  | _ => (u.parsed.name.text,text)

def address (g : ModuleGraph) (u : UnitSource) (type : Bool) (text : String) :=
  let (owner,n) := locate u text
  canonical g owner n type

theorem location (state : Matches s u) (ok : member (Names.collect g) s t = .ok (owner,n,d)) :
    locate u t.text = (owner.unit.parsed.name.text,n) := by
  unfold member at ok
  unfold locate
  cases found : Vive.Identifier.qualified t.text with
  | none =>
    have parts : t.text.splitOn "." = [t.text] := (Text.splitOn_one _ '.').mpr ⟨rfl,Text.unqualified_iff.mp found⟩
    simp only [found] at ok
    rw [parts]
    cases Except.ok.inj ok
    rw [state.unit]
  | some parts =>
    obtain ⟨alias,key_⟩ := parts
    simp only [found] at ok
    split at ok <;> try contradiction
    rename_i plain
    simp only [pure_bind] at ok
    obtain ⟨full,tail⟩ := Text.qualified_iff.mp found
    have parts : t.text.splitOn "." = [alias,key_] := (Text.splitOn_two _ '.').mpr
      ⟨by simp [full],(Text.contains_false ..).mp (Bool.eq_false_iff.mpr plain),tail⟩
    rw [parts]
    dsimp only
    rw [←state.labels,Std.HashMap.contains_eq_isSome_getElem?]
    cases local_ : s.declarations[t.text]? <;> simp only [local_,pure_bind] at ok
    case some item =>
      cases Except.ok.inj ok
      rw [state.unit]
      rfl
    simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte]
    cases dst : s.imports[alias]? <;> simp only [dst,pure_bind] at ok
    · cases ok
    rename_i target
    cases lookup : (Names.collect g).modules[target]? <;> simp only [lookup,pure_bind] at ok
    · cases ok
    have label := (entries g _ _ lookup).2.1
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases Except.ok.inj ok
    rw [label,←state.imports,Std.HashMap.getD_eq_getD_getElem?,dst,Option.getD_some]

end ViveProofs.Effects.Link.Directory
