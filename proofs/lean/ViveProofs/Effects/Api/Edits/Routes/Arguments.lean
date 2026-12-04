-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Api.Edits.Written
import ViveProofs.Inference.Package.Implementation.Arguments

/-! An ordinary alias binds parameters by name. The surviving
    input list retains its order, type expressions and modes,
    along with the callee’s result and optional grant. -/
namespace ViveProofs.Effects.Api.Edits.Routes
open Vive.Surface
open Vive.Surface.Resolve

open Vive.Core.Result (bind_ok)
open Inference.Package
variable {bound : Std.HashMap String Expr} {inputs : Std.HashSet String}

def labels (args : Array (Token × Expr)) := args.toList.map (·.1.text)

def remaining (ns : List String) (p : Parameter) := !ns.contains p.1.1

def cut (ns : List String) (fn : Form) := {fn with params := fn.params.filter (remaining ns)}

private theorem contains (bs : List (Token × Expr)) (seed : Option Expr) (n : String) :
    (bs.foldl (Implementation.pick n) seed).isSome = (seed.isSome || (bs.map (·.1.text)).contains n) := by
  induction bs generalizing seed with
  | nil => simp
  | cons b bs ih =>
    rw [List.foldl_cons,ih]
    by_cases eq : b.1.text = n
    · simp [Implementation.pick,eq]
    · have no : (n == b.1.text) = false := by simp [Ne.symm eq]
      simp [Implementation.pick,eq,no,List.contains_cons]

private theorem names {bs : Array (Token × Expr)} (ok : bs.foldlM (bindActual s inputs) {} = .ok bound) (n : String) :
    bound.contains n = (labels bs).contains n := by
  have eq := congrFun (Implementation.bind_all ok) n
  rw [Std.HashMap.contains_eq_isSome_getElem?,eq,Implementation.supplied,contains]
  rfl

private theorem one (ok : forwardArgument ds a target bound (start,pre) p = .ok (ps,args)) :
    ps.toList.map parameter = start.toList.map parameter ++ if bound.contains p.name.text then [] else [parameter p] := by
  unfold forwardArgument at ok
  dsimp only at ok
  cases slot : p.type <;> rw [slot] at ok <;> try contradiction
  cases tag : bound[p.name.text]? <;> simp [tag] at ok
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ok)
    simp [Std.HashMap.contains_eq_isSome_getElem?,tag,parameter,forwardedToken,slot]
  · repeat' (split at ok <;> try contradiction)
    all_goals obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ok)
    all_goals simp [Std.HashMap.contains_eq_isSome_getElem?,tag]

private theorem actual (bs : List String) (hit : ∀ n, bound.contains n = bs.contains n)
    (ps : List ParamDecl) (read : ps.foldlM (forwardArgument ds a target bound) (ins,pre) = .ok (out,args)) :
    out.toList.map parameter = ins.toList.map parameter ++ (ps.map parameter).filter (remaining bs) := by
  induction ps generalizing ins pre with
  | nil => cases read; simp
  | cons p ps ih =>
    obtain ⟨⟨params,vars⟩,step,rest⟩ := bind_ok read
    rw [ih rest,one step,hit]
    by_cases in_ : p.name.text ∈ bs <;> simp [remaining,parameter,in_,List.filter_cons]

theorem elided (ok : applyForward .derived ds a fn callee bindings f = .ok out) :
    form out = cut (labels bindings) (form f) := by
  unfold applyForward at ok
  obtain ⟨ps,visible,ok⟩ := bind_ok ok
  cases Except.ok.inj visible
  obtain ⟨bound,initial,ok⟩ := bind_ok ok
  obtain ⟨⟨inputs,params⟩,run,ok⟩ := bind_ok ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  cases Except.ok.inj ok
  rw [←Array.foldlM_toList] at run
  have law := actual _ (names initial) _ run
  unfold form cut
  dsimp only
  rw [law]
  rfl

end ViveProofs.Effects.Api.Edits.Routes
