-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Correspondence
import ViveProofs.Inference.Bodies.Blocks.Body

/-! Statement occurrences share a procedure table and
    the current result type. A successful source block
    extends the store while preserving both contracts. -/
namespace ViveProofs.Inference.Bodies.Occurrences.Statements
open Vive.Surface Vive.Surface.Elaboration Unification

abbrev Law := Assignment → Catalog → Ty → Receipt → Prop

def cmd (s : Stmt) : Law := fun _ reg t => Command reg t s
def cmds (xs : List Stmt) : Law := fun _ reg t => Script reg t xs

def Written (plan : Conversions.Heads) (q z : Problem) (why : Law) :=
  ∀ σ, Model z.store σ → ∃ p, why σ (withDomains plan.target (table q σ)) q.result p ∧ Wrote q z σ p

structure Journey (plan : Conversions.Heads) (q z : Problem) (why : Law) : Prop where
  motion : ∃ cs, Conversions.Scripts.Flow q z cs
  writes : Written plan q z why

theorem Journey.after (j : Journey plan q z why) (ctx : Conversions.Scripts.Entry plan q) : Conversions.Scripts.Entry plan z :=
  let ⟨_,h⟩ := j.motion; ctx.after h

theorem Journey.env (j : Journey plan q z why) : z.env = q.env := let ⟨_,h⟩ := j.motion; h.same.env
theorem Journey.table (j : Journey plan q z why) : Occurrences.table z = Occurrences.table q :=
  let ⟨_,h⟩ := j.motion; table_eq h.signatures
theorem Journey.result (j : Journey plan q z why) : z.result = q.result := let ⟨_,h⟩ := j.motion; h.same.result
theorem Journey.retains (j : Journey plan q z why) (m : Model z.store σ) : Model q.store σ :=
  let ⟨_,h⟩ := j.motion; h.preserves _ m

theorem Journey.join (a : Journey plan q z first) (b : Journey plan z u next_)
    (rule : ∀ {σ r t p v}, first σ r t p → next_ σ r t v → whole σ r t (p ++ v)) : Journey plan q u whole := by
  obtain ⟨_,s⟩ := a.motion
  obtain ⟨_,f⟩ := b.motion
  refine ⟨⟨_,s.then f⟩,?_⟩
  intro σ m
  obtain ⟨_,h,x⟩ := a.writes σ (b.retains m)
  obtain ⟨_,g,y⟩ := b.writes σ m
  rw [a.table,a.result] at g
  exact ⟨_,rule h g,x.then y⟩

theorem Journey.wrap (j : Journey plan u v rule) (left : Blocks.Delta q u cs) (l : Quiet q u)
    (right : Blocks.Delta v z ds) (r : Quiet v z) : Journey plan q z rule := by
  obtain ⟨_,k⟩ := j.motion
  refine ⟨⟨_,((Conversions.erased left).then k).then (Conversions.erased right)⟩,?_⟩
  intro σ m
  obtain ⟨p,h,w⟩ := j.writes σ (right.preserves σ m)
  rw [table_eq left.same.signatures,left.same.result] at h
  exact ⟨p,h,((l σ).enter w).leave (r σ)⟩

theorem tracks (map_ : Blocks.Tracks q v r m) (ok : Parser.Reads m q y z) : ∃ cs, Blocks.Delta q z cs := by
  unfold Blocks.Tracks at map_
  rw [Blocks.observe_ok ok] at map_
  exact let ⟨cs,p⟩ := map_; ⟨cs,p.state⟩

theorem flow (map_ : Conversions.Scripts.Tracks q v r m) (ok : Parser.Reads m q y z) : ∃ cs, Conversions.Scripts.Flow q z cs := by
  unfold Conversions.Scripts.Tracks at map_
  rw [Blocks.observe_ok ok] at map_
  exact let ⟨cs,_,p⟩ := map_; ⟨cs,p.move⟩

def One (plan : Conversions.Heads) (env : TypeEnv) (s : Stmt) :=
  ∀ {q : Problem} {lead y z}, Conversions.Scripts.Entry plan q → q.env = env → Parser.Reads (Blocks.action s lead) q y z → Written plan q z (cmd s)

def Good (plan : Conversions.Heads) (env : TypeEnv) (s : Stmt) :=
  Blocks.Form plan.allowed env s ∧ One plan env s

theorem Good.journey (h : Good plan env s) (e : Conversions.Scripts.Entry plan q) (eq : q.env = env)
    (ok : Parser.Reads (Blocks.action s lead) q y z) : Journey plan q z (cmd s) :=
  ⟨flow (Conversions.Scripts.verifies h.1 q lead e eq) ok,h.2 e eq ok⟩

def Block (plan : Conversions.Heads) (env : TypeEnv) (xs : Array Stmt) :=
  ∀ {q : Problem} {top y z}, Conversions.Scripts.Entry plan q → q.env = env → Parser.Reads (statements xs top) q y z → Journey plan q z (cmds xs.toList)

end ViveProofs.Inference.Bodies.Occurrences.Statements
