-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Termination.Programs
import Vive.Compiler.Correspondence.Lexical.Termination.Affine
import Vive.Compiler.Correspondence.Lexical.Termination.Segments.Reader
import Vive.Compiler.Correspondence.Lexical.Termination.Symbolic.Interval
import Vive.Compiler.Correspondence.Lexical.Termination.Contracts.Reader

/-! Validate a call order over the lexical declarations, caching each
    proved callee. The search depth bounds the inspection of nested
    definitions. An accepted proof covers every possible execution. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace Termination
open SmallStep
open Core (Result)

structure Ranking where
  loop : (e : Scalar) → (body : Block) → Result (PLift (Descent (iteration e body.run)))
  labels : (first : Scalar) → (steps : Array (Option Scalar)) → Result (PLift (LabelOrder first steps))

private def constant? (e : Scalar) (body : Block) : Option (PLift (Descent (iteration e body.run))) :=
  match h : stripped e with
  | .lit n =>
    if ne : n ≠ 1 then
      some ⟨Descent.rank (fun _ => 0) (fun run => by
        obtain ⟨_,_,truth,_⟩ := entered run
        exact (ne (read_literal h truth).symm).elim)⟩
    else none
  | _ => none

def simple : Ranking where
  loop := fun e body => (constant? e body <|> affine? e body <|> Symbolic.once? e body <|> Symbolic.interval? e body).elim (.error "missing descent for a lexical loop") .ok
  labels := fun first steps => (Segments.check first steps).elim (.error "missing descent for labelled segments") .ok

private structure Cache (p : Borrowed.Program) where
  keys : List String := []
  proved : ∀ k ∈ keys, Settled p k

private def Cache.add (cache : Cache p) (key : String) (settled : Settled p key) : Cache p :=
  ⟨key::cache.keys,fun n member => by
    rcases List.mem_cons.mp member with rfl|rest
    · exact settled
    · exact cache.proved n rest⟩

private abbrev Search (p : Borrowed.Program) := StateT (Cache p) Result

private def each {valid : α → Prop} (check : (x : α) → Search p (PLift (valid x))) : (xs : List α) → Search p (PLift (∀ x ∈ xs, valid x))
  | [] => pure ⟨by simp⟩
  | x::xs => do
    let h ← check x
    let t ← each check xs
    return ⟨by simpa using And.intro h.down t.down⟩

private def all {valid : Fin n → Prop} (check : (i : Fin n) → Search p (PLift (valid i))) : Search p (PLift (∀ i, valid i)) := do
  let h ← each check (List.finRange n)
  return ⟨fun i => h.down i (List.mem_ofFn.mpr ⟨i,rfl⟩)⟩

private def inspect (r : Ranking) (callee : (k : String) → Search p (PLift (ok k))) :
    (b : Block) → Search p (PLift (Bounded ok b))
  | .labels expr steps => do
    let rank ← r.labels expr steps
    let first ← each callee (calls expr)
    let parts ← all (fun (i : Fin steps.size) => each callee (called steps[i]))
    return ⟨first.down,parts.down,rank.down⟩
  | .done | .transfer .. => pure ⟨True.intro⟩
  | .declare _ _ v b | .assign _ _ v b | .effect _ v b => do
    let expr ← each callee (calls v)
    let rest ← inspect r callee b
    return ⟨expr.down,rest.down⟩
  | .inspect _ v _ bodies rest => do
    let expr ← each callee (calls v)
    let cases_ ← all (fun i => inspect r callee (bodies i))
    let after_ ← inspect r callee rest
    return ⟨expr.down,cases_.down,after_.down⟩
  | .branch _ v yes no b => do
    let cond ← each callee (calls v)
    let y ← inspect r callee yes
    let n ← inspect r callee no
    let rest ← inspect r callee b
    return ⟨cond.down,y.down,n.down,rest.down⟩
  | .loop _ v body b => do
    let rank ← r.loop v body
    let cond ← each callee (calls v)
    let pass ← inspect r callee body
    let rest ← inspect r callee b
    return ⟨cond.down,pass.down,rest.down,rank.down⟩
  | .count _ _ v body b => do
    let expr ← each callee (calls v)
    let pass ← inspect r callee body
    let rest ← inspect r callee b
    return ⟨expr.down,pass.down,rest.down⟩
  | .ret _ v => each callee (called v)

private def find (r : Ranking) (p : Borrowed.Program) : Nat → (key : String) → Search p (PLift (Settled p key))
  | 0,key => throw s!"unresolved call order at '{key}'"
  | n+1,key => do
    let cache ← get
    if h : key ∈ cache.keys then return ⟨cache.proved key h⟩
    match hit : p key with
    | none => throw s!"missing lexical declaration '{key}'"
    | some d =>
      let child (k : String) : Search p (PLift (Child p d k)) := do
        match name : d.resolve k with
        | none => return ⟨fun _ eq => by rw [name] at eq; cases eq⟩
        | some dst =>
          if absent : (p dst).isNone then
            return ⟨fun _ eq => by cases Option.some.inj (name.symm.trans eq); exact Settled.absent (Option.isNone_iff_eq_none.mp absent)⟩
          let next ← find r p n dst
          return ⟨fun t target => by cases Option.some.inj (name.symm.trans target); exact next.down⟩
      let done : PLift (Settled p key) ← try
        let body ← inspect r child d.decl.body.body
        pure ⟨Settled.intro hit body.down⟩
      catch failure =>
        let lookup := fun dst => ((find r p n dst).run' cache).toOption
        match Contracts.check lookup key with
        | some answer => pure answer
        | none => throw failure
      modify (Cache.add · key done.down)
      return done

def certify (p : Borrowed.Program) (key : String) (depth : Nat) (r : Ranking := simple) : Result (PLift (Settled p key)) :=
  (find r p depth key).run' ⟨[],by simp⟩

end Termination

end Vive.Compiler.Correspondence.Lexical
