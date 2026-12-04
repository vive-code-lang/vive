-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Aggregate
import ViveProofs.Parser.Pass

/-! Argument lowering evaluates each child once in declaration order,
    threading the build state and accumulating its word vector. -/
namespace ViveProofs.Surface.Layout.Positions
open Vive.Surface Vive.Surface.Layout

open Vive.Surface.Lowering
open Aggregate (arguments recordValue alternativeValue taggedWords fieldValue?)

abbrev Produces (c : Context) (p : Emit α) (s : Build) (x : α) (t : Build) := Parser.Reads (p c) s x t

theorem produces_bind (a : Emit α) (f : α → Emit β) :
    Produces c (a >>= f) s b t ↔ ∃ x u, Produces c a s x u ∧ Produces c (f x) u b t :=
  Parser.reads_bind (a c) (fun x => f x c)

theorem produces_pure (x : α) : Produces c (pure x) s y t ↔ x = y ∧ s = t :=
  Parser.reads_pure x

abbrev Eval := Expr → Emit Value

inductive Evaluates (c : Context) (eval : Eval) : List Expr → Build → List Value → Build → Prop
  | nil : Evaluates c eval [] s [] s
  | cons (head : Produces c (eval x) s v u) (rest : Evaluates c eval xs u vs t) :
      Evaluates c eval (x::xs) s (v::vs) t

def chunks (vs : List Value) := vs.map (·.operands.toList)
def joined (vs : List Value) := (chunks vs).flatten.toArray

private def collect (eval : Eval) (acc : Array String) (a : Expr) : Emit (Array String) := do
  return acc ++ (← eval a).operands

private theorem arguments_fold (eval : Eval) (args : Array Expr) :
    arguments eval args = args.toList.foldlM (collect eval) #[] := by
  let a := fun (x : Expr) (_ : Array String) => eval x
  let g := fun (_ : Expr) (m : Array String) (v : Value) => m ++ v.operands
  have eq := List.forIn_yield_eq_foldlM (l := args.toList) a g #[]
  unfold arguments
  simp only [←Array.forIn_toList,pure_bind,bind_pure,bind_pure_comp,map_pure]
  change (forIn args.toList #[] fun x m => (fun t => ForInStep.yield (g x m t)) <$> a x m) = _
  rw [eq]
  unfold collect
  simp only [bind_pure_comp]
  rfl

theorem joined_cons : joined (v::vs) = v.operands ++ joined vs := by
  simp [joined,chunks]

private theorem collected (eval : Eval) : Produces c (collect eval acc x) s b t ↔
    ∃ v, Produces c (eval x) s v t ∧ acc ++ v.operands = b := by
  unfold collect
  rw [produces_bind]
  simp only [produces_pure]
  constructor
  · rintro ⟨v,u,head,out,rfl⟩; exact ⟨v,head,out⟩
  · rintro ⟨v,head,out⟩; exact ⟨v,t,head,out,rfl⟩

private theorem gathered (xs : List Expr) (eval : Eval) (s acc) :
    Produces c (xs.foldlM (collect eval) acc) s b t ↔
      ∃ vs, Evaluates c eval xs s vs t ∧ acc ++ joined vs = b := by
  induction xs generalizing acc s with
  | nil =>
    rw [List.foldlM_nil,produces_pure]
    constructor
    · rintro ⟨rfl,rfl⟩; exact ⟨[],.nil,by simp [joined,chunks]⟩
    · rintro ⟨vs,path,eq⟩
      cases path
      exact ⟨by simpa [joined,chunks] using eq,rfl⟩
  | cons x xs ih =>
    rw [List.foldlM_cons,produces_bind]
    simp only [collected,ih]
    constructor
    · rintro ⟨_,u,⟨v,one,rfl⟩,vs,tail,eq⟩
      exact ⟨v::vs,.cons one tail,by simpa [joined_cons,Array.append_assoc] using eq⟩
    · rintro ⟨_,path,eq⟩
      cases path with
      | cons one tail => exact ⟨_,_,⟨_,one,rfl⟩,_,tail,by simpa [joined_cons,Array.append_assoc] using eq⟩

theorem arguments_iff (eval : Eval) : Produces c (arguments eval args) s xs t ↔
    ∃ vs, Evaluates c eval args.toList s vs t ∧ joined vs = xs := by
  rw [arguments_fold,gathered]
  simp

theorem Evaluates.unique (h : Evaluates c eval xs s vs t) (other : Evaluates c eval xs s us end_) :
    vs = us ∧ t = end_ := by
  induction h generalizing us end_ with
  | nil => cases other;exact ⟨rfl,rfl⟩
  | cons one rest ih =>
    cases other with
    | cons head tail =>
      obtain ⟨rfl,rfl⟩ := EStateM.Result.ok.inj (one.symm.trans head)
      obtain ⟨rfl,rfl⟩ := ih tail
      exact ⟨rfl,rfl⟩

end ViveProofs.Surface.Layout.Positions
