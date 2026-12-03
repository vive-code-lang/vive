-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Assembly.Block
import ViveProofs.CoreSyntax.Physical.Assembly.Declaration

/-! Reading the raw frame and assembly leaf is equivalent to the
    grammar applied to the original row and clause boundaries. -/
namespace ViveProofs.CoreSyntax.Ebnf.Assembly
open Grammar.Rule (ref)
open Vive.Core (Line)
open Vive.Core.Syntax (RawProc)
open Vive.Source (Signature)
open Physical.Assembly (declaration_iff leaf)

def Read (hd : Line) (src : Array Line) (raw : RawProc) (f : Signature) :=
  ∃ args, hd.words = "private"::"asm"::args ∧ RawProc.assembly hd args src = .ok raw ∧
    Signature.parse raw.sig = .ok f

def Source (g : Grammar.Rules) (hd : Line) (src : List Line) :=
  ∃ name, ∃ s : Segments, hd.words = ["private","asm","proc",name] ++ s.words ∧ Header.Name name ∧
    s.canonical ∧ Grouped g (ref "storage-signature") s.groups ∧ Groups g src

theorem Rules.read_iff (r : Rules g) : (∃ raw frame, Read hd src raw frame) ↔ Source g hd src.toList := by
  constructor
  · rintro ⟨raw,f,args,tag,parse,frame⟩
    obtain ⟨n,ws,vs,rfl,valid,ne,parts,rfl⟩ := declaration_iff.mp parse
    obtain ⟨s,eq,canon,term⟩ := r.methods.signature_iff.mp ⟨f,frame⟩
    exact ⟨n,s,by rw [tag,eq]; rfl,valid,canon,term,r.groups_iff.mpr ⟨vs,ne,parts⟩⟩
  · rintro ⟨n,s,tag,name,ok,signature,groups⟩
    obtain ⟨vs,ne,body⟩ := r.groups_iff.mp groups
    obtain ⟨f,read⟩ := r.methods.signature_iff.mpr ⟨s,rfl,ok,signature⟩
    exact ⟨leaf hd n s.words vs,f,_,tag,declaration_iff.mpr ⟨_,_,_,rfl,name,ne,body,rfl⟩,read⟩

theorem Source.original (src : Source g hd body) (r : Rules g) :
    ∃ parts, Grouped g (ref "storage-assembly") parts ∧ parts.flatten = hd.words ++ ["\n"] ++ content body ++ finish := by
  obtain ⟨_,s,tag,name,_,sig,groups⟩ := src
  obtain ⟨f,spec⟩ := (r.methods.form s).mp sig
  exact ⟨_,r.derives name spec groups,by rw [tag,Assembly.original]⟩

end ViveProofs.CoreSyntax.Ebnf.Assembly
