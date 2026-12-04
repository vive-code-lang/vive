-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Package.Binding

/-! Forwarding arguments stay free of source-variable occurrences after lexical and physical name resolution. -/
namespace ViveProofs.Inference.Origins

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

namespace Package
open Vive.Surface.Package
open Vive.Core.Result (bind_ok)
open ViveProofs.Surface

open Effects.Package.Claims (forwarding select_function)
open Effects.Package.Implementation (resolved_body)

def Constant (xs : Array (Token × Expr)) := ∀ a ∈ xs, Quiet a.2

private theorem rewritten (args : Constant xs) (r : NameRewrite)
    (read : xs.mapM (fun (t,e) => do return (t,← r.expr e)) = .ok ys) : Constant ys := by
  intro y seen
  obtain ⟨⟨t,e⟩,member,changed⟩ := ((Rewrite.mapM_ok ..).mp read).mem_right seen
  obtain ⟨_,rel,eq⟩ := bind_ok changed
  cases Except.ok.inj eq
  have rewrite_ := (Rewrite.expression_iff (Rewrite.observing r) ..).mp rel
  intro bs k u edge
  exact args _ member _ _ _ (edge.original rewrite_)

theorem admissible (src : Admissible d) (ok : linkDeclaration ctx d = .ok out) : Admissible out := by
  intro fn target args value output
  obtain ⟨_,_,f,origin,bs,decl,forward_,_⟩ := forwarding ok ⟨fn,target,args,value,output,rfl⟩
  obtain ⟨_,body,_,link_⟩ := select_function ok decl
  simp [linkFunction,body,forward_] at link_
  obtain ⟨_,_,link_⟩ := bind_ok link_
  obtain ⟨_,read,link_⟩ := bind_ok link_
  cases link_
  cases DeclValue.function.inj value
  have pass := resolved_body read
  rw [body, forward_, resolvedBody, output] at pass
  obtain ⟨ys,rewrite_,pass⟩ := bind_ok pass
  obtain ⟨_,_,pass⟩ := bind_ok pass
  cases pass
  exact rewritten (src _ _ _ decl forward_) _ rewrite_

end Package

end ViveProofs.Inference.Origins
