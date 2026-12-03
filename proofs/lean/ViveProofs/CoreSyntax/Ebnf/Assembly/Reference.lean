-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Reference
import ViveProofs.CoreSyntax.Ebnf.Assembly.Declaration

/-! Return the worker and frame alongside proofs for the two raw
    readers and the linked storage grammar. -/
namespace ViveProofs.CoreSyntax.Ebnf
open Vive.Core (Result Line)
open Vive.Core.Syntax (RawProc)
open Vive.Source (Signature)

def Reference.assemblyRules (r : Reference md) : Assembly.Rules r.rules := ⟨r.assembly,r.methods⟩

structure Assembly.Certificate (g : Grammar.Rules) (hd : Line) (src : Array Line) where
  worker : RawProc
  frame : Signature
  parsed : Assembly.Read hd src worker frame
  syntax_ : Assembly.Source g hd src.toList

def Reference.readAssembly (r : Reference md) (hd : Line) (src : Array Line) :
    Result (Assembly.Certificate r.rules hd src) :=
  match eq : hd.words with
  | "private"::"asm"::args =>
    match parse : RawProc.assembly hd args src with
    | .error e => .error e
    | .ok worker =>
      match sig : Signature.parse worker.sig with
      | .error e => .error e
      | .ok f =>
        have ok : Assembly.Read hd src worker f := ⟨_,eq,parse,sig⟩
        .ok ⟨worker,f,ok,r.assemblyRules.read_iff.mp ⟨_,_,ok⟩⟩
  | _ => .error "expected a private assembly block"

theorem Reference.assembly_iff (r : Reference md) :
    (r.readAssembly hd src).isOk ↔ Assembly.Source r.rules hd src.toList := by
  constructor
  · intro h
    cases e : r.readAssembly hd src with
    | error msg => rw [e] at h; cases h
    | ok proof => exact proof.syntax_
  · intro h
    obtain ⟨raw,f,ws,eq,parse,sig⟩ := r.assemblyRules.read_iff.mpr h
    unfold readAssembly
    split
    · rename_i words head
      have e : ws = words := by simpa using eq.symm.trans head
      subst words
      split
      · rename_i bad err; simp [parse] at err
      · rename_i out ok
        have e := Except.ok.inj (parse.symm.trans ok)
        subst out
        split
        · rename_i bad err; simp [sig] at err
        · rfl
    · rename_i bad; exact (bad ws eq).elim

end ViveProofs.CoreSyntax.Ebnf
