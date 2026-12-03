-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Implementation.Labels
import ViveProofs.Effects.Forward

/-! A forwarding body retains the callee's formal order.
    Each label contributes its supplied actual or a reference
    to the corresponding residual parameter. This source rule
    reads the authored bindings without a hash table. -/

namespace ViveProofs.Inference.Package.Implementation

open Vive.Surface

open Resolve
open Vive.Core.Result (bind_ok)

abbrev Bindings := Array (Token × Expr)
abbrev Selection := String → Option Expr

def pick (name : String) (value : Option Expr) (binding : Token × Expr) :=
  if binding.1.text = name then some binding.2 else value

def supplied (bindings : Bindings) : Selection := fun name => bindings.toList.foldl (pick name) none

private theorem bind_one (ok : bindActual s names input arg = .ok out) (key : String) :
    out[key]? = pick key input[key]? arg := by
  obtain ⟨t,v⟩ := arg
  unfold bindActual at ok
  dsimp only at ok
  split at ok <;> try contradiction
  cases ok
  simp [pick,Std.HashMap.getElem?_insert]

private theorem bind_list (xs : List (Token × Expr)) (ok : xs.foldlM (bindActual s names) input = .ok out) (key : String) :
    out[key]? = xs.foldl (pick key) input[key]? := by
  induction xs generalizing input with
  | nil => cases ok; rfl
  | cons x xs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨mid,one,more⟩ := bind_ok ok
    rw [ih more,bind_one one,List.foldl_cons]

theorem bind_all {bindings : Bindings} (ok : bindings.foldlM (bindActual s names) {} = .ok out) :
    (fun n => out[n]?) = supplied bindings := by
  rw [←Array.foldlM_toList] at ok
  funext n
  simpa [supplied] using bind_list _ ok n

def actual (site : Token) (binds : Selection) (n : String) (i : Nat) : Expr :=
  (binds n).getD (.name {site with text := n,ordinal := i+1})

def arguments (site : Token) (binds : Selection) (names : List String) (start : Nat := 0) :=
  (names.zipIdx start).map fun (n,i) => actual site binds n i

def residual (binds : Selection) (names : List String) := names.filter (fun n => (binds n).isNone)

private theorem one (ok : forwardArgument ds a target bound (ins,args) p = .ok (outs,exprs)) :
    let binds := fun (k : String) => bound[k]?
    labels outs = labels ins ++ (residual binds [p.name.text]).toArray ∧
      exprs = args.push (actual a.decl.name binds p.name.text args.size) := by
  unfold forwardArgument at ok
  dsimp only at ok
  cases ty : p.type <;> rw [ty] at ok <;> try contradiction
  cases x : bound[p.name.text]? <;> simp [x] at ok
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ok)
    simp [labels,residual,actual,forwardedToken,x,Array.append_singleton]
  · repeat' (split at ok <;> try contradiction)
    all_goals obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ok)
    all_goals simp [labels,residual,actual,x]

private theorem series (ps : List ParamDecl) (ok : ps.foldlM (forwardArgument ds a target bound) (ins,args) = .ok (outs,exprs)) :
    let binds := fun (k : String) => bound[k]?
    let names := ps.map (·.name.text)
    (labels outs).toList = (labels ins).toList ++ residual binds names ∧
      exprs.toList = args.toList ++ arguments a.decl.name binds names args.size := by
  induction ps generalizing ins args with
  | nil =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj ok)
    simp [residual,arguments]
  | cons x xs ih =>
    obtain ⟨⟨mid,vs⟩,step,further⟩ := bind_ok ok
    obtain ⟨count,values⟩ := ih further
    obtain ⟨keys,rfl⟩ := one step
    rw [keys] at count
    constructor
    · by_cases ref : x.name.text ∈ bound <;> simpa [residual,List.filter_cons,ref] using count
    · simpa [arguments] using values

structure Forwards (name target : Token) (bindings : Bindings) (names : Array String) (fn : FunctionDecl) : Prop where
  inputs : (labels fn.params).toList = residual (supplied bindings) names.toList
  call : fn.body = .statements #[.ret name.toSite (some (.call target (arguments name (supplied bindings) names.toList).toArray))]

theorem applied (ok : applyForward policy ds a f target bindings base = .ok fn) :
    ∃ ps, policy.parameters a.owner.unit.label target base.params = .ok ps ∧
      Forwards a.decl.name target bindings (labels ps) fn := by
  unfold applyForward at ok
  obtain ⟨ps,choose,ok⟩ := bind_ok ok
  obtain ⟨bound,fill,ok⟩ := bind_ok ok
  obtain ⟨⟨params,args⟩,walk,ok⟩ := bind_ok ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  cases Except.ok.inj ok
  rw [←Array.foldlM_toList] at walk
  have used := series ps.toList walk
  rw [bind_all fill] at used
  have names : ps.toList.map (·.name.text) = (labels ps).toList := by simp [labels]
  dsimp only at used
  rw [names] at used
  have eq : args = (arguments a.decl.name (supplied bindings) (labels ps).toList).toArray := by
    simpa using congrArg List.toArray used.2
  exact ⟨ps,choose,by simpa [labels] using used.1,by rw [eq]⟩

end ViveProofs.Inference.Package.Implementation
