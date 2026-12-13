-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Syntax.RawProc
import ViveProofs.CoreSyntax.Physical.Assembly.Body
import ViveProofs.CoreSyntax.Header.Symbols

/-! A private assembly leaf requires a procedure header and at least
    one target section. The header's physical signature is retained. -/
namespace ViveProofs.CoreSyntax.Physical.Assembly
open Vive.Core (Line)
open Vive.Core.Syntax (RawProc)
open Vive.Core.Assembly (Variant)
open Header (Symbol bind_iff declaration_iff)

def leaf (header : Line) (name : String) (sig : List String) (vs : List Variant) : RawProc :=
  {header, name, sig, isPrivate := true, foreignMode := .noescape, nativeLeaf := some (.assembly vs)}

def Declaration (header : Line) (args : List String) (rows : List Line) (out : RawProc) :=
  ∃ name sig vars, args = "proc"::name::sig ∧ Symbol name ∧ vars ≠ [] ∧ Body rows vars ∧ leaf header name sig vars = out

theorem Declaration.read (h : Declaration header args body.toList out) : RawProc.assembly header args body = .ok out := by
  obtain ⟨key,sig,vars,rfl,valid,ne,assembled,rfl⟩ := h
  have assembled' := (body_iff _ (vs := vars.reverse)).mpr (by simpa using assembled)
  have id := declaration_iff.mpr ⟨valid,rfl⟩
  simp [RawProc.assembly,←Array.foldlM_toList,assembled',id,ne,leaf,bind,Except.bind,pure,Except.pure]

theorem declaration (read : RawProc.assembly header args body = .ok out) : Declaration header args body.toList out := by
  unfold RawProc.assembly at read
  split at read
  case h_2 => cases read
  rename_i name sig
  obtain ⟨vs,got,read⟩ := bind_iff.mp read
  dsimp only at read
  rw [←Array.foldlM_toList] at got
  by_cases none : vs = []
  · simp [none,bind,Except.bind] at read
  · simp [none,bind_iff,declaration_iff,pure,Except.pure] at read
    obtain ⟨_,⟨valid,rfl⟩,rfl⟩ := read
    exact ⟨_,_,vs.reverse,rfl,valid,by simpa using none,(body_iff _).mp got,rfl⟩

theorem declaration_iff : RawProc.assembly header args body = .ok out ↔ Declaration header args body.toList out :=
  ⟨declaration,Declaration.read⟩

theorem Declaration.variants (h : Declaration header args rows out) :
    out.header = header ∧ out.isPrivate = true ∧ out.foreignMode = .noescape ∧
    ∃ vars, out.nativeLeaf = some (.assembly vars) ∧ vars ≠ [] ∧ Body rows vars := by
  obtain ⟨_,_,vs,_,_,ne,origin,rfl⟩ := h
  exact ⟨rfl,rfl,rfl,vs,rfl,ne,origin⟩

end ViveProofs.CoreSyntax.Physical.Assembly
