-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Frame
import Vive.Core.Reference.Library.Span
import Vive.Core.Reference.Provider.Attempt

/-! Reach a chosen native call by following the checked local instructions.
    The resulting cursor can be composed with a continuation in the
    provider interpreter. Prefix calls use the ordinary reader summaries. -/
namespace Vive.Core.Reference.Library.Transfer

open Adapter Provider
variable {I W V : Type} {e : World I W V}

structure Cursor (e : World I W V) (p : Checked) (q : CheckedProc)
    (f : I → Machine.Frame) (m pc : Nat) where
  out : Template W V
  final : Nat
  span : ∀ x, ∃ n, Machine.Span p (e x).policy n (.next (f x) [] ((e x).memory m))
    (.next (site e q pc out x) [] ((e x).memory final))

theorem Cursor.runs (c : Cursor e p q first m pc) (x : I) {σ : Type} {oracle : Oracle σ} {h stop mem k} :
    Execution p (e x).policy oracle (first x) [] ((e x).memory m) h stop mem k ↔
      Execution p (e x).policy oracle (site e q pc c.out x) [] ((e x).memory c.final) h stop mem k :=
  let ⟨_,path⟩ := c.span x
  Execution.after_span path

namespace Cursor
variable {s : Template W V}

private def before (rest : Cursor e p q g n end_)
    (step : ∀ x, Machine.advance p (e x).policy (f x) [] ((e x).memory m) = .ok (.next (g x) [] ((e x).memory n))) :
    Cursor e p q f m end_ :=
  ⟨rest.out,rest.final,fun x => let ⟨_,tail⟩ := rest.span x; ⟨_,.next (step x) tail⟩⟩

private def call (here : q.code[pc]? = some (.step (.call name types args windows) y n))
    (found : Machine.findProc p name = .ok callee) (plain : callee.decl.nativeLeaf.isSome = false)
    (b : Binding e s args windows) (worker : Summary e p (entry e callee b.passed) m) (covers : args.length ≤ worker.out.size)
    (rest : Cursor e p q (site e q (if worker.ok then y else n) (b.resumed worker.out)) worker.final end_) :
    Cursor e p q (site e q pc s) m end_ where
  out := rest.out
  final := rest.final
  span := fun x => by
    obtain ⟨_,_,call_⟩ := Machine.Span.call (f:=site e q pc s x) (ks:=[]) here (b.prepare x)
      found plain (worker.returns x) (b.resume x worker.out covers)
    obtain ⟨_,tail⟩ := rest.span x
    exact ⟨_,call_.append tail⟩

private def ops (e : World I W V) (p : Checked) (q : CheckedProc) (end_ : Nat) :
    Reader.PathOps e p q (fun pc s m => Cursor e p q (site e q pc s) m end_) where
  stop? pc s m := if h : pc = end_ then some ⟨s,m,by cases h; intro; exact ⟨0,.nil⟩⟩ else none
  ret? _ := none
  jump h a := a.before fun _ => by simp [Machine.advance,site,h,pure,Except.pure]
  step h op a := a.before fun x => Library.advance_step h (op.sound x)
  call := call

def from? [DecidableEq W] [DecidableEq V] (r : Reader e p) (q : CheckedProc) (start : Nat) (s : Template W V) (pc m : Nat) (again := false) :=
  Reader.follow r r.summarize? (ops e p q pc) (q.code.size+1) again start s m

def seek? [DecidableEq W] [DecidableEq V] (r : Reader e p) (q : CheckedProc) (s : Template W V) (pc m : Nat) :
    Option (Cursor e p q (entry e q s) m pc) := do
  let count := q.decl.locals.length
  if vacant : VacantLocals q count then
    let got ← from? r q 0 (s.enter count) pc m
    have eq : site e q 0 (s.enter count) = entry e q s := by
      funext x; simp [site,entry,Env.enter _ _ vacant,Machine.frame]
    return eq ▸ got
  none

end Cursor

end Vive.Core.Reference.Library.Transfer
