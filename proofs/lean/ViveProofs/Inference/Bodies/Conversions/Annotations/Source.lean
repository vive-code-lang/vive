-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Permutation.Order
import ViveProofs.Inference.Bodies.Occurrences.Rows.Source

/-! A report belongs to a selected typing of its
    procedure in one of the group's possible worlds.
    The demand vector determines every occurrence
    under that world's procedure and domain tables. -/
namespace ViveProofs.Inference.Bodies.Conversions.Annotations
open Vive.Surface Vive.Surface.Elaboration Unification

open Headers (Schema)
open Occurrences.Rows (Report Describes)
open Permutation (Body)

abbrev incoming (s : Schema) := Setup.Environments s (Setup.Declared s)
abbrev typing (s : Schema) (ws : Array Work) := Groups.Typing s ws (Setup.Declared s)
abbrev selected (s : Schema) (ws : Array Work) := Permutation.chosenRule (incoming s) (Groups.coding s) ws.toList
abbrev catalog (s : Schema) (v : World) := Occurrences.withDomains (Groups.destinations s) v.procedures

def At (s : Schema) (ws : Array Work) (v : World) (w : Work) (r : Report) :=
  ∃ ds, Body (selected s ws) w v ds ∧ Occurrences.Rows.Describes (catalog s v) w ds r

def Possible (s : Schema) (ws : Array Work) (w : Work) (r : Report) := ∃ v, typing s ws v ∧ At s ws v w r

theorem describes (h : Body (selected s ws) w v ds) : ∃ r, Occurrences.Rows.Describes (catalog s v) w ds r :=
  let ⟨_,source,_⟩ := h; Occurrences.Rows.describes_with source

theorem possible_ (h : typing s ws v) (hit : w ∈ ws) : ∃ r, At s ws v w r := by
  have raw : Permutation.Total (incoming s) (selected s ws) ws.toList v :=
    (Permutation.typed_iff Permutation.regular) ▸ h
  obtain ⟨hs,ds,val⟩ := raw.2 w (Array.mem_toList.mpr hit)
  obtain ⟨r,e⟩ := describes (show Body (selected s ws) w v ds from ⟨hs,val⟩)
  exact ⟨r,ds,⟨hs,val⟩,e⟩

theorem agreement (ok : Groups.valid s ws (Setup.Declared s)) (v_ : typing s ws v) (m : w ∈ ws)
    (a : At s ws v w x) (b : At s ws v w y) : x = y := by
  have fixed : Permutation.Uniform (incoming s) (Groups.coding s) s.env ws.toList :=
    (Permutation.per_body Permutation.regular).mp ok
  obtain ⟨start,h,u⟩ := fixed
  obtain ⟨ds,first,report⟩ := a
  obtain ⟨us,next,other⟩ := b
  have member := Array.mem_toList.mpr m
  obtain ⟨xs,one⟩ := h.2 w member
  have p : (Permutation.product (selected s ws)).Whole (incoming s) ws.toList v := by
    obtain ⟨prior,ds,rule⟩ := v_
    exact ((Permutation.product _).whole_iff).mpr ⟨prior,ds,(Permutation.selected Permutation.regular).mp rule⟩
  have same_ := u v p w member
  have eq := (same_ _ _ one first).1.symm.trans (same_ _ _ one next).1
  rw [eq] at report
  exact report.unique other

end ViveProofs.Inference.Bodies.Conversions.Annotations
