-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Forwarding

/-! A scalar view of a physical frame attaches all synthetic formals to its callable site, so it supplies no indexed variable. -/
namespace ViveProofs.Inference.Origins

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

open ViveProofs.Parser.Frames (project value_iff)

def HeaderOnly (n : Token) (v : DeclValue) :=
  ∃ fn, v = .function fn ∧ (∀ xs, fn.body ≠ .statements xs) ∧ (∀ p ∈ fn.params, p.name.toSite = n.toSite)

theorem HeaderOnly.no_edge (h : HeaderOnly d.name d.value) (edge : Edge d k t) : False := by
  obtain ⟨fn,v,body,params⟩ := h
  obtain ⟨_,sep,_,shape,link⟩ := edge
  cases DeclValue.function.inj (shape.symm.trans v)
  cases link with
  | parameter mem =>
    obtain ⟨p,seen,rfl⟩ := List.mem_map.mp mem
    exact sep (congrArg Site.key (params p (Array.mem_toList.mp seen)))
  | body eq _ => exact body _ eq

theorem frame_header (line proc sig body) : HeaderOnly (project line proc sig body).1 (project line proc sig body).2 := by
  refine ⟨_,rfl,(by intro xs eq;cases eq),?_⟩
  intro p mem
  dsimp only at mem
  obtain ⟨⟨⟨n,ty⟩,mode⟩,_,rfl⟩ := Array.mem_map.mp mem
  rfl

theorem frame_signature (read : valueSignature? decl = some d) : HeaderOnly d.name d.value := by
  obtain ⟨p,sig,_,_,_,same⟩ := value_iff.mp ⟨d,read,rfl⟩
  have kept := frame_header decl.header p sig decl.body
  rw [same] at kept
  exact kept

theorem frame_admissible (read : valueSignature? decl = some d) : Admissible d := by
  obtain ⟨p,sig,_,_,_,same⟩ := value_iff.mp ⟨d,read,rfl⟩
  intro fn target bindings val args
  have eq := (congrArg Prod.snd same).trans val
  cases DeclValue.function.inj eq
  cases args

end ViveProofs.Inference.Origins
