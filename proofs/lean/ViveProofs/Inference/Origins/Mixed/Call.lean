-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Original
import Vive.Source.ValueContracts
import ViveProofs.Text.Split

/-! Each value-call projection of a frame has a qualified name or the exact key of a physical declaration in the local unit. -/
namespace ViveProofs.Inference.Origins.Mixed

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

open ViveProofs.Parser.Frames (value_iff)
open ViveProofs.Text (splitOn_one)

def Qualified (n : String) := '.' ∈ n.toList

def Physical (g : ModuleGraph) (u : UnitSource) (n : String) :=
  ∃ f, g.frames[u.parsed.name.text]? = some f ∧ ∃ d ∈ f.unit.declarations, ∃ p, d.procedure = some p ∧
    p.name = n ∧ Grammar.Lexical.Name n

def Synthesized (g : ModuleGraph) (u : UnitSource) (d : Decl) :=
  HeaderOnly d.name d.value ∧ Admissible d ∧ (Qualified d.name.text ∨ Physical g u d.name.text)

def selector (imports : Std.HashMap String String) (owner_ n : String) :=
  match n.splitOn "." with
  | [alias,member] => (imports.getD alias "",member)
  | _ => (owner_,n)

theorem selector_direct (plain : ¬ Qualified n) : selector imports owner_ n = (owner_,n) := by
  have split_ : n.splitOn "." = [n] := (splitOn_one n '.').mpr ⟨rfl,plain⟩
  simp [selector,split_]

theorem inserted {g : ModuleGraph} {u : UnitSource} (loc : selector imports u.parsed.name.text n = (origin_,member))
    (frame : g.frames[origin_]? = some pending)
    (decl : pending.unit.declarations.find? (·.procedure.any (·.name == member)) = some d)
    (sig : valueSignature? d = some r) :
    Synthesized g u {r with name := {r.name with text := n},isPublic := false} := by
  obtain ⟨p,_,same,name,_,_⟩ := value_iff.mp ⟨r,sig,rfl⟩
  have key_ : p.name = member := by simpa [same] using Array.find?_some decl
  have approved := frame_admissible sig
  have header := frame_signature sig
  refine ⟨header,approved,?_⟩
  by_cases dot : Qualified n
  · exact .inl dot
  rw [selector_direct dot] at loc
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj loc
  exact .inr ⟨pending,frame,d,Array.mem_of_find?_eq_some decl,p,same,key_,key_ ▸ name⟩

def Added (g : ModuleGraph) (u v : UnitSource) :=
  v.label = u.label ∧ v.parsed.name = u.parsed.name ∧ ∃ ds : List Decl,
    v.parsed.declarations.toList = u.parsed.declarations.toList ++ ds ∧ (ds.map (·.name.text)).Nodup ∧
    ∀ r ∈ ds, Synthesized g u r

end ViveProofs.Inference.Origins.Mixed
