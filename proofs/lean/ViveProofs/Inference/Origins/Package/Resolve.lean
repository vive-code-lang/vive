-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Resolution
import Vive.Surface.Package.Resolve

/-! Resolving a package member preserves its header site and parameter tokens, and traces each lexical binding through body rewriting. -/
namespace ViveProofs.Inference.Origins

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

namespace Package
open Vive.Surface.Package
open Vive.Core.Result (bind_ok)
open ViveProofs.Surface

private theorem token_site (ok : Vive.Surface.Package.Names.resolve ctx t = .ok r) : t.toSite = r.toSite := by
  unfold Vive.Surface.Package.Names.resolve at ok
  repeat' first
    | split at ok
    | simp only [pure_bind] at ok
    | obtain ⟨_,_,ok⟩ := bind_ok ok
  all_goals cases ok <;> rfl

private theorem parameter {p : ParamDecl} {h : TypeRef → Except String TypeRef}
    (ok : (do return {p with type := ← p.type.mapM h} : Except String ParamDecl) = .ok q) : p.name = q.name := by
  obtain ⟨_,_,ok⟩ := bind_ok ok
  cases Except.ok.inj ok
  rfl

private theorem statement (ok : resolvedBody ctx ps src = .ok (.statements ys)) :
    ∃ p xs, src = .statements xs ∧ Rewrite.Block p xs ys := by
  cases src <;> simp only [resolvedBody] at ok
  all_goals
    repeat' obtain ⟨_,_,ok⟩ := bind_ok ok
    cases ok
  exact ⟨_,_,rfl,Rewrite.block (by assumption)⟩

theorem resolved (ok : resolvedFn ctx f required = .ok g) : From f g := by
  unfold resolvedFn at ok
  cases required <;> simp only [Bool.false_eq_true,↓reduceIte] at ok
  all_goals
    obtain ⟨ps,params,ok⟩ := bind_ok ok
    obtain ⟨_,_,ok⟩ := bind_ok ok
    obtain ⟨body,read,ok⟩ := bind_ok ok
    cases ok
    constructor
    · first | (cases params; rfl) | exact param_names ((Rewrite.mapM_ok ..).mp params) (fun _ _ got => parameter got)
    intro ys eq
    change body = .statements ys at eq
    subst body
    exact statement read

def Adjusted (f g : FunctionDecl) :=
  written g = written f ∧ (∀ xs, g.body = .statements xs → f.body = .statements xs)

theorem Adjusted.source (h : Adjusted f g) (e : Source (written g) g k t) : Source (written f) f k t := by
  rw [h.1] at e
  cases e with
  | parameter mem => exact .parameter mem
  | body shape lex => exact .body (h.2 _ shape) lex

private theorem adjusted (flag : Bool) (f : FunctionDecl) : Adjusted f (if flag then {f with body := .provider n #[]} else f) := by
  split <;> exact ⟨rfl,by simp⟩

theorem link (ok : linkFunction ctx d f = .ok out) (hit : Edge out k t) :
    d.name.toSite = out.name.toSite ∧ Source (written f) f k t := by
  unfold linkFunction at ok
  obtain ⟨_,name,ok⟩ := bind_ok ok
  obtain ⟨_,val,ok⟩ := bind_ok ok
  cases ok
  obtain ⟨_,_,_,fn,src⟩ := hit
  cases DeclValue.function.inj fn
  exact ⟨token_site name, (adjusted ..).source ((resolved val).source src)⟩

end Package

end ViveProofs.Inference.Origins
