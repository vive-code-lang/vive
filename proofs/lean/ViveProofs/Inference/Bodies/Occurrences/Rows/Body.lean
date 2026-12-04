-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Rows.Bindings
import ViveProofs.Inference.Bodies.Occurrences.Statements.Program

/-! Reading a body begins with the bound parameter
    locations and ends with its source receipt applied
    to those bindings. The returned row is their snapshot. -/
namespace ViveProofs.Inference.Bodies.Occurrences.Rows
open Vive.Surface Vive.Surface.Elaboration Unification

open ViveProofs.Parser (Reads reads_bind)
open Group (Header ReadyGroup)

private theorem segments {w : Work} (code : w.function.body = .statements xs)
    (ok : Parser.Reads (w.generate sig ty) q row z) :
    ∃ u, Parser.Reads (Group.bindAll sig.params.toList) (w.start ty q) () u ∧
      Parser.Reads (statements xs true) u true z ∧ row = w.snapshot z := by
  unfold Parser.Reads at ok
  rw [Group.generate_eq,Blocks.check_eq code] at ok
  obtain ⟨_,u,params_,rest⟩ := (reads_bind ..).mp ok
  obtain ⟨_,v,read,last⟩ := (reads_bind ..).mp rest
  obtain ⟨eq,ez⟩ := EStateM.Result.ok.inj last
  subst z
  obtain ⟨stop,_,r,p⟩ := (reads_bind ..).mp read
  cases stop <;> cases p
  exact ⟨u,params_,r,eq.symm⟩

def TraceWith (dest : Conversions.Targets) (q z : Problem) (σ : Assignment) (f : Signature) (xs : Array Stmt) (p : Receipt) :=
  Script (withDomains dest (table q σ)) (σ f.result) xs.toList p ∧
    tape z σ = tape q σ ++ p.operands ∧ marks z σ = p.write (seeded (slots f.params.toList σ))

theorem generate_with (ctx : Conversions.Groups.Entry plan q) (header : Header q w sig ty)
    (code : w.function.body = .statements xs) (forms : Blocks.Forms plan.allowed q.env xs)
    (ok : Parser.Reads (w.generate sig ty) q row z) (m : Model z.store σ) :
    row = w.snapshot z ∧ ∃ p, TraceWith plan.target q z σ sig xs p := by
  obtain ⟨u,params_,read,eq⟩ := segments code ok
  let s := w.start ty q
  have init := ctx.start (w := w) (header.ordinary ctx.inputs.ready)
  have bound : Group.Bounded s sig.params.toList := header.bound ctx.inputs.base
  obtain ⟨_,delta⟩ := Statements.tracks (Group.formals sig.params.toList init.context.base bound) params_
  have r := Statements.all forms (init.after (Conversions.erased delta)) delta.same.env read
  have model := delta.preserves σ (r.retains m)
  have ret := header.result ctx.inputs.ready model
  obtain ⟨p,decl,write⟩ := r.writes σ m
  have tbl : table u = table q := table_eq delta.same.signatures
  have t : u.result = σ sig.result := delta.same.result.trans ret.symm
  rw [tbl,t] at decl
  obtain ⟨tape_,places⟩ := loaded params_ σ
  have h := write.tape
  have v := write.marks
  rw [tape_] at h
  rw [places] at v
  exact ⟨eq,p,decl,h,v⟩

abbrev Trace := TraceWith Conversions.DiscoveryRules.noTargets

theorem generate (ctx : ReadyGroup allowed q) (header : Header q w sig ty)
    (code : w.function.body = .statements xs) (forms : Blocks.Forms allowed q.env xs)
    (ok : Parser.Reads (w.generate sig ty) q row z) (m : Model z.store σ) :
    row = w.snapshot z ∧ ∃ p, Trace q z σ sig xs p :=
  generate_with (Conversions.DiscoveryRules.groupEntry ctx) header code forms ok m

end ViveProofs.Inference.Bodies.Occurrences.Rows
