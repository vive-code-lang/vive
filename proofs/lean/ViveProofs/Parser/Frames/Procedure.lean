-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Frames.Formals
import ViveProofs.Parser.Frames.Braces
import ViveProofs.CoreSyntax.Header.Frame

/-! Exact translation of a braced physical procedure. The assembled
    entry and both exit clauses satisfy the Core header grammar; the
    cold marker, declared name, source line and retained body originate
    in the same token sequence. -/
namespace ViveProofs.Parser.Frames
open Vive.Surface (Cursor Token Parse)
open Vive.Surface.Frame (parseDeclaration)
open Vive.Source (Signature)
open CoreSyntax.Header (signature_iff)
open Operands (procedure_name_iff arguments_iff)

def clause (fields : List String) := if fields.isEmpty then ["-"] else fields

open Vive.Surface.Frame.TypeNames (expandNotation mapSlot) in
def signatureWords (args : List (Vive.Source.SlotMode × String)) (success negative : List String) :=
  let inputs := args.flatMap fun (mode,slot) => mode.words slot
  let entry := if args.any (·.1.explicitAccess) then "(" :: inputs ++ [")"] else ["in"] ++ clause inputs
  (entry ++ ["ok"] ++ clause success ++ ["err"] ++ clause negative).map (mapSlot expandNotation)

def assembly (file : Option String) (start : Token) (name : String) (cold : Bool)
    (words : List String) (f : Signature) (ts : Array Token) : Vive.Surface.Frame.Declaration :=
  {procedure := ⟨name,f,cold⟩,
   header := ⟨start.line,["proc",name] ++ (if cold then ["cold"] else []) ++ words,file,start.column⟩,body := ts}

inductive Procedure (file : Option String) (s : Cursor) : Vive.Surface.Frame.Declaration → Cursor → Prop
  | parsed (proc : (token s).text = "proc") (head : Name (advance s) name cold u)
      (params : Formals u args v) (ok : (token v).text = "ok") (yes : Args (advance v) success w)
      (err : (token w).text = "err") (no : Args (advance w) negative x)
      (valid : CoreSyntax.Header.Frame (signatureWords args success negative) f) (body : Body x tokens t) :
      Procedure file s (assembly file (token s) name cold (signatureWords args success negative) f tokens) t

theorem lift_iff (m : Except String α) : Reads (liftM m : Parse α) s val t ↔ m = .ok val ∧ s = t := by
  cases m with
  | error e =>
    constructor
    · intro h; cases h
    · intro h; cases h.1
  | ok a =>
    constructor
    · intro h; cases h; exact ⟨rfl,rfl⟩
    · rintro ⟨h,e⟩; cases h; cases e; rfl

private theorem mapped_iff (m : Except String α) (report : String → String) :
    m.mapError report = .ok v ↔ m = .ok v := by cases m <;> simp [Except.mapError]

theorem procedure_iff (init : Live s) : Reads (parseDeclaration path file) s decl t ↔ Procedure file s decl t := by
  simp only [parseDeclaration,Vive.Surface.Frame.readMasks,pure_bind,bind_assoc,reads_bind,reads_peek,reads_expect,reads_pure,lift_iff,mapped_iff,
    signature_iff,body_iff,and_assoc,Prod.exists,exists_and_left,exists_eq_left']
  constructor
  · rintro ⟨proc,_,name,cold,u,n,args,v,fs,ok,_,yes,w,good,err,_,no,x,bad,f,frame,ts,y,region,rfl,rfl⟩
    have after := init.take (by simp [proc])
    have sign : Name _ _ _ _ := (procedure_name_iff after).mp n
    have params := formals_iff.mp fs
    have live := params.live (sign.live after)
    have enter := live.take (by simp [ok])
    have success : Args _ _ _ := (arguments_iff enter).mp good
    have branch := (success.live enter).take (by simp [err])
    exact .parsed proc sign params ok success err ((arguments_iff branch).mp bad) frame region
  · rintro ⟨proc,n,ps,ok,yes,err,no,f,body⟩
    exact ⟨proc,(),_,_,_,(procedure_name_iff (init.take (by simp [proc]))).mpr n,_,_,ps.read,ok,(),_,_,yes.reads,
      err,(),_,_,no.reads,_,f,_,_,body,rfl,rfl⟩

theorem Procedure.live (h : Procedure file s decl t) (init : Live s) : Live t := by
  obtain ⟨proc,n,ps,ok,yes,err,no,_,body⟩ := h
  have live := ps.live (n.live (init.take (by simp [proc])))
  have after := yes.live (live.take (by simp [ok]))
  exact body.live (no.live (after.take (by simp [err])))

theorem Procedure.span (h : Procedure file s decl t) : Span s t := by
  obtain ⟨_,n,ps,_,yes,_,no,_,body⟩ := h
  have after := (Span.advance.trans n.span).trans ps.span
  have head := (((after.trans .advance).trans yes.span).trans .advance).trans no.span
  exact head.trans body.span

theorem Procedure.retained (h : Procedure file s decl t) (init : Live s) :
    ∃ u, Span s u ∧ Declarations.Group "{" "}" u t ∧
      Segment s.tokens u.pos decl.body.toList.dropLast t.pos ∧ decl.body.back? = some ((token t).toSite.token "<eof>") := by
  obtain ⟨proc,n,ps,ok,yes,err,no,_,body⟩ := h
  have live := ps.live (n.live (init.take (by simp [proc])))
  have before := yes.live (live.take (by simp [ok]))
  have ready := no.live (before.take (by simp [err]))
  have first := (Span.advance.trans n.span).trans ps.span
  have span := (((first.trans .advance).trans yes.span).trans .advance).trans no.span
  exact ⟨_,span,body.group ready,span.tokens ▸ body.segment ready,body.marker⟩

end ViveProofs.Parser.Frames
