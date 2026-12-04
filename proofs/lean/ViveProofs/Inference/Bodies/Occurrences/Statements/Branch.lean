-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Statements.Expected
import ViveProofs.Inference.Bodies.Occurrences.Statements.Region

/-! The conditional checks both lexical arms. The
    pending-observation updates at their boundaries
    preserve the marks accumulated by each arm. -/
namespace ViveProofs.Inference.Bodies.Occurrences.Statements
open Vive.Surface Vive.Surface.Elaboration Unification

open ViveProofs.Parser (reads_bind)
open Blocks.Arms (Set Empty reset next visit)

private def arm (site : Site) (before : Set) (xs : Array Stmt) (prior : Option Set) :=
  modify (reset before) >>= fun _ => Elaboration.nested (statements xs) >>= next site prior

private theorem visit_map (ls : List α) (k : α → β) (f : β → Solve Bool) (prior) :
    visit site before (f ∘ k) ls prior = visit site before f (ls.map k) prior := by
  induction ls generalizing prior with
  | nil => rfl
  | cons x xs ih => simp [visit,funext ih]

private theorem pair (e : Expr) (ys ns : Array Stmt) (q : Problem) :
    Blocks.branchPair e ys ns q = (arm e.site q.pending ys none >>= arm e.site q.pending ns >>= Blocks.Arms.close) q := by
  let args := #[ys,ns]
  let f := fun (xs : Array Stmt) => statements xs
  unfold Blocks.branchPair
  rw [Blocks.Arms.branches_eq]
  change visit _ q.pending (f ∘ Subtype.val) args.attach.toList none q = _
  rw [visit_map,show args.attach.toList.map Subtype.val = [ys,ns] from by simp [args]]
  simp [visit,arm,bind_assoc,f]

private theorem process (go : Block plan env xs) (ctx : Conversions.Scripts.Entry plan q) (same : q.env = env)
    (zero : (before : Set).isEmpty) (empty_ : Empty prior) (ok : Parser.Reads (arm site before xs prior) q out z) :
    Journey plan q z (cmds xs.toList) ∧ Empty out := by
  have step := Conversions.erased (Blocks.Arms.restore ctx.plain zero)
  change Parser.Reads (nested (statements xs) >>= next site prior) (reset before q) out z at ok
  obtain ⟨v,u,first,end_⟩ := (reads_bind ..).mp ok
  have mid := ctx.after step
  have b := go.nested mid same first
  obtain ⟨r,read,h,_⟩ := Blocks.Arms.next_spec (site := site) u (b.after mid).settled prior empty_ v
  obtain ⟨rfl,rfl⟩ := EStateM.Result.ok.inj (read.symm.trans end_)
  obtain ⟨_,d⟩ := b.motion
  refine ⟨⟨⟨_,step.then d⟩,?_⟩,h⟩
  intro σ m
  obtain ⟨v,k,w⟩ := b.writes σ m
  exact ⟨v,k,w.tape,w.marks⟩

theorem branch (test_ : Term plan.allowed e) (yes : Block plan env ys) (no : Block plan env ns) :
    One plan env (.branch e ys ns) := by
  intro q lead y z ctx same ok σ m
  rw [Blocks.branch_method] at ok
  obtain ⟨_,u,first,run⟩ := (reads_bind ..).mp ok
  unfold Parser.Reads at run
  rw [pair,bind_assoc] at run
  obtain ⟨a,_,one,rest⟩ := (reads_bind ..).mp run
  obtain ⟨b,_,two,done_⟩ := (reads_bind ..).mp rest
  have cond := test test_ ctx.context first
  have g := cond.after ctx
  have s := cond.env.trans same
  obtain ⟨left,after⟩ := process yes g s g.settled Blocks.Arms.empty_none one
  obtain ⟨right,_⟩ := process no (left.after g) (left.env.trans s) g.settled after two
  have bits : Journey plan _ _ (fun _ reg t p => ∃ i j, Value reg e boolTy i ∧ Script reg t ys.toList j ∧ p = i ++ j) :=
    cond.join left fun x y => ⟨_,_,x,y,rfl⟩
  have all : Journey plan _ _ (cmd (.branch e ys ns)) := bits.join right fun ⟨_,_,x,y,eq⟩ n => by rw [eq]; exact .branch x y n
  cases done_
  obtain ⟨v,k,w⟩ := all.writes σ m
  exact ⟨v,k,w.tape,w.marks⟩

end ViveProofs.Inference.Bodies.Occurrences.Statements
