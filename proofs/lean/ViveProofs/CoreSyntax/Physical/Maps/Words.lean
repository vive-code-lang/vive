-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.LayoutFamilies
import ViveProofs.CoreSyntax.Physical.Bytes.Layouts
import ViveProofs.CoreSyntax.Header.Names
import ViveProofs.Text.Split

/-! A tag and layout, or a parameter and its domain, occupy one
    colon-delimited word. Both sides are physical identifiers. -/
namespace ViveProofs.CoreSyntax.Physical.Maps
open Vive.Core (ByteLayout)
open Header (Name)

def joined (a b : String) := a ++ ":" ++ b

local instance : Decidable (Name s) := by
  unfold Name Grammar.Lexical.Name Grammar.Lexical.Subsequent Grammar.Lexical.Initial
  split <;> infer_instance

theorem inplace_name : Name "inplace" := by decide

theorem spelling (l : ByteLayout) : Name l.spelling := by
  cases l <;> decide

theorem noColon (id_ : Name n) : ':' ∉ n.toList :=
  id_.excludes (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide)

theorem colon_iff {s x y : String} : s.splitOn ":" = [x,y] ↔ s = joined x y ∧ ':' ∉ x.toList ∧ ':' ∉ y.toList := by
  have sep := Text.splitOn_two (a := x) (b := y) s ':'
  have bytes : (joined x y).toList = x.toList ++ ':' :: y.toList := by
    change (x.toList ++ [':']) ++ y.toList = _
    simp
  rw [← bytes] at sep
  exact sep.trans (and_congr_left (fun _ => ⟨String.ext,congrArg String.toList⟩))

theorem divided (a : Name x) (b : Name y) : (joined x y).splitOn ":" = [x,y] :=
  colon_iff.mpr ⟨rfl,noColon a,noColon b⟩

abbrev Layout := String × ByteLayout

def Element (text : String) (tag : Layout) := text = joined tag.1 tag.2.spelling ∧ Name tag.1

def Distinct (items : List Layout) := (items.map Prod.fst).Nodup

theorem absent {p : String} (xs : List (String × α)) : xs.lookup p = none ↔ p ∉ xs.map Prod.fst := by
  rw [List.lookup_eq_none_iff]
  simp only [List.mem_map,bne_iff_ne]
  exact ⟨fun h ⟨x,m,e⟩ => h x m e.symm,fun h x m e => h ⟨x,m,e.symm⟩⟩

end ViveProofs.CoreSyntax.Physical.Maps
