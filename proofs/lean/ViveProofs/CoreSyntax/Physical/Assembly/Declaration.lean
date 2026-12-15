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

def leaf (header : Line) (name : String) (f : Vive.Source.Signature) (vs : List Variant) : RawProc :=
  {header,name,isPrivate := true,worker := .foreign ⟨⟨name,f,false⟩,.assembly vs,.noescape,none,none,none⟩}

def Declaration (header : Line) (args : List String) (rows : List Line) (out : RawProc)
    (given : Option Vive.Source.Procedure := none) :=
  ∃ name sig vars f, args = "proc"::name::sig ∧ Symbol name ∧ vars ≠ [] ∧ Body rows vars ∧
    RawProc.signature given sig = .ok f ∧ leaf header name f vars = out

theorem Declaration.read (h : Declaration header args body.toList out given) : RawProc.assembly header args body given = .ok out := by
  obtain ⟨key,sig,vars,f,rfl,valid,ne,assembled,parsed,rfl⟩ := h
  have assembled' := (body_iff _ (vs := vars.reverse)).mpr (by simpa using assembled)
  have id := declaration_iff.mpr ⟨valid,rfl⟩
  simp [RawProc.assembly,←Array.foldlM_toList,assembled',id,ne,parsed,leaf,RawProc.native,bind,Except.bind,pure,Except.pure]

theorem declaration (read : RawProc.assembly header args body given = .ok out) : Declaration header args body.toList out given := by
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
    obtain ⟨_,⟨valid,rfl⟩,f,parsed,rfl⟩ := read
    exact ⟨_,_,vs.reverse,f,rfl,valid,by simpa using none,(body_iff _).mp got,parsed,rfl⟩

theorem declaration_iff : RawProc.assembly header args body given = .ok out ↔ Declaration header args body.toList out given :=
  ⟨declaration,Declaration.read⟩

theorem Declaration.variants (h : Declaration header args rows out given) :
    out.header = header ∧ out.isPrivate = true ∧ ∃ b vars,
      out.worker = .foreign b ∧ b.mode = .noescape ∧ b.target = .assembly vars ∧ vars ≠ [] ∧ Body rows vars := by
  obtain ⟨_,_,vs,_,_,_,ne,origin,_,rfl⟩ := h
  exact ⟨rfl,rfl,_,vs,rfl,rfl,rfl,ne,origin⟩

end ViveProofs.CoreSyntax.Physical.Assembly
