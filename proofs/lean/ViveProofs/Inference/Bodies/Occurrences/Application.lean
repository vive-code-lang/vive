-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Argument

/-! The actual argument traversal writes one ordered
    sequence of occurrence marks. The selected callee
    supplies the lexical result and input vector. -/
namespace ViveProofs.Inference.Bodies.Occurrences
open Vive.Surface Vive.Surface.Elaboration Unification

open ViveProofs.Parser (reads_bind)
open scoped Persistence

def ReadyExpr (plan : Conversions.Heads) (a : Expr) := Term plan.allowed a ∧ Reader plan a

def inputTypes (fs : List Formal) (σ : Assignment) := fs.map fun p => σ p.2.1

def Supplied (plan : Conversions.Heads) (q z : Problem) (args : List Expr) (fs : List Formal) :=
  Persistence.Retains q.store z.store ∧ ∀ σ, Model z.store σ →
    ∃ p, Arguments (withDomains plan.target (table q σ)) args (inputTypes fs σ) p ∧ Wrote q z σ p

def group (t : Token) (args : List Expr) (fs : List Formal) (init : Calls.Roots) :=
  (args.zip fs).foldlM (fun z p => actual t z p.1 p.2) init

theorem arguments {args : List Expr} (each : ∀ a ∈ args, ReadyExpr plan a) (ctx : Conversions.Input plan q)
    (slots : Inputs q fs) (size : args.length = fs.length)
    (run : Parser.Reads (group t args fs base) q names z) : Supplied plan q z args fs := by
  induction args generalizing q fs base with
  | nil =>
    cases fs with
    | cons => simp at size
    | nil => cases run; exact ⟨fun _ h => h,fun σ _ => ⟨_,.nil,.refl _ σ⟩⟩
  | cons a args ih =>
    cases fs with
    | nil => simp at size
    | cons p ps =>
      obtain ⟨form,expr⟩ := each a (.head _)
      obtain ⟨bound,copy⟩ := slots p (.head _)
      change Parser.Reads (actual t base a p >>= group t args ps) q names z at run
      obtain ⟨n,u,start,rest⟩ := (reads_bind ..).mp run
      have build := Conversions.actual_correct (t := t) (roots := base) (Conversions.reads form) ctx bound copy
      unfold Parser.Reads at start
      rw [start] at build
      obtain ⟨_,_,h⟩ := build
      have after := h.move.inputs slots
      have next := ih (fun x k => each x (.tail _ k)) (ctx.after h.move)
        (fun slot k => after slot (.tail _ k)) (Nat.succ.inj size) rest
      refine ⟨fun σ m => h.move.preserves σ (next.1 σ m),?_⟩
      intro σ m
      obtain ⟨_,v,x⟩ := passed expr ctx bound copy start (next.1 σ m)
      obtain ⟨_,vs,xs⟩ := next.2 σ m
      rw [table_eq h.move.signatures] at vs
      exact ⟨_,.cons v vs,x.then xs⟩

private theorem target {t : Token} (ok : Parser.Reads (mark t i) q v z) (σ) :
    v = i ∧ Wrote q z σ (proc t (σ i)) := by
  unfold mark at ok
  obtain ⟨_,_,call,done_⟩ := (reads_bind ..).mp ok
  obtain ⟨eq,r⟩ := note done_ σ
  exact ⟨eq,(quiet call σ).enter r⟩

@[local infer_steps] theorem mark_keeps (t : Token) (i) : Persistence.Preserving (mark t i) := by
  unfold mark
  retains_types

private theorem invoked {args : Array Expr} (each : ∀ a ∈ args, ReadyExpr plan a) (ctx : Conversions.Input plan q)
    (which : plan.target t = none) (sig : q.signatures[t.text]? = some f) (inputs : Inputs q f.params.toList)
    (ok : Parser.Reads (invoke t args f) q v z) : Paints plan q z (.call t args) v := by
  have eq : args.size = f.params.size := by
    by_cases ne : args.size = f.params.size
    · exact ne
    obtain ⟨_,_,bad⟩ := mismatched (t := t) ne q
    cases ok.symm.trans bad
  rw [sized eq,Traversal.foldPairsM_eq] at ok
  obtain ⟨_,_,first,end_⟩ := (reads_bind ..).mp ok
  have all := arguments (fun _ k => each _ (Array.mem_toList.mp k)) ctx inputs eq first
  intro σ m
  obtain ⟨_,gs,r⟩ := all.2 σ (rewind end_ m)
  obtain ⟨rfl,at_⟩ := target end_ σ
  exact ⟨_,.call which (lookup_contract sig σ) gs,r.then at_⟩

theorem call (head : plan.procedure fn) {args : Array Expr} (each : ∀ a ∈ args, ReadyExpr plan a) : Core plan (.call fn args) := by
  intro q i v z ctx slot ok σ m
  obtain ⟨f,sig,copy⟩ := ctx.base.calls fn head
  obtain ⟨u,step,_,eq,run⟩ := invocation (args := args) ctx.ready sig i
  unfold Parser.Reads at ok
  rw [run] at ok
  have found : q.signatures[fn.text]? = some f := sig.2.2
  have inputs : Inputs q f.params.toList := by
    intro p hit
    exact ⟨(ctx.base.allocated _ _ found).2 p (Array.mem_toList.mp hit),copy p (Array.mem_toList.mp hit)⟩
  have read := invoked each (ctx.after (Conversions.erased step)) head.2 (step.same.signatures.symm ▸ found) (inputs.after step) ok
  obtain ⟨_,data,w⟩ := read σ m
  rw [table_eq step.same.signatures] at data
  exact ⟨_,data,(compressed eq σ).enter w⟩

end ViveProofs.Inference.Bodies.Occurrences
