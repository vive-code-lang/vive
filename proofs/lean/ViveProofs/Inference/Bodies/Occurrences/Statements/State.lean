-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Correspondence
import ViveProofs.Inference.Bodies.Blocks.Body

/-! Statement occurrences share a procedure table and
    the current result type. A successful source block
    extends the store while preserving both contracts. -/
namespace ViveProofs.Inference.Bodies.Occurrences.Statements
open Vive.Surface Vive.Surface.Elaboration Unification

abbrev Law := Assignment → Registry → Ty → Receipt → Prop

def cmd (s : Stmt) : Law := fun _ reg t => Command reg t s
def cmds (xs : List Stmt) : Law := fun _ reg t => Script reg t xs

def Written (q z : Problem) (why : Law) :=
  ∀ σ, Model z.store σ → ∃ p, why σ (table q σ) q.result p ∧ Wrote q z σ p

structure Journey (q z : Problem) (why : Law) : Prop where
  motion : ∃ cs, Blocks.Delta q z cs
  writes : Written q z why

theorem Journey.after (j : Journey q z why) (ctx : Blocks.Entry allowed q) : Blocks.Entry allowed z :=
  let ⟨_,h⟩ := j.motion; ctx.after h

theorem Journey.env (j : Journey q z why) : z.env = q.env := let ⟨_,h⟩ := j.motion; h.same.env
theorem Journey.table (j : Journey q z why) : Occurrences.table z = Occurrences.table q :=
  let ⟨_,h⟩ := j.motion; table_eq h.same.signatures
theorem Journey.result (j : Journey q z why) : z.result = q.result := let ⟨_,h⟩ := j.motion; h.same.result
theorem Journey.retains (j : Journey q z why) (m : Model z.store σ) : Model q.store σ :=
  let ⟨_,h⟩ := j.motion; h.preserves _ m

theorem Journey.join (a : Journey q z first) (b : Journey z u next_)
    (rule : ∀ {σ r t p v}, first σ r t p → next_ σ r t v → whole σ r t (p ++ v)) : Journey q u whole := by
  obtain ⟨_,s⟩ := a.motion
  obtain ⟨_,f⟩ := b.motion
  refine ⟨⟨_,s.then f⟩,?_⟩
  intro σ m
  obtain ⟨_,h,x⟩ := a.writes σ (b.retains m)
  obtain ⟨_,g,y⟩ := b.writes σ m
  rw [a.table,a.result] at g
  exact ⟨_,rule h g,x.then y⟩

theorem Journey.wrap (j : Journey u v rule) (left : Blocks.Delta q u cs) (l : Quiet q u)
    (right : Blocks.Delta v z ds) (r : Quiet v z) : Journey q z rule := by
  obtain ⟨_,k⟩ := j.motion
  refine ⟨⟨_,(left.then k).then right⟩,?_⟩
  intro σ m
  obtain ⟨p,h,w⟩ := j.writes σ (right.preserves σ m)
  rw [table_eq left.same.signatures,left.same.result] at h
  exact ⟨p,h,((l σ).enter w).leave (r σ)⟩

theorem tracks (map_ : Blocks.Tracks q v r m) (ok : Parser.Reads m q y z) : ∃ cs, Blocks.Delta q z cs := by
  unfold Blocks.Tracks at map_
  rw [Blocks.observe_ok ok] at map_
  exact let ⟨cs,p⟩ := map_; ⟨cs,p.state⟩

def One (allowed : Token → Prop) (env : TypeEnv) (s : Stmt) :=
  ∀ {q : Problem} {lead y z}, Blocks.Entry allowed q → q.env = env → Parser.Reads (Blocks.action s lead) q y z → Written q z (cmd s)

def Good (allowed : Token → Prop) (env : TypeEnv) (s : Stmt) :=
  Blocks.Form allowed env s ∧ One allowed env s

theorem Good.journey (h : Good allowed env s) (e : Blocks.Entry allowed q) (eq : q.env = env)
    (ok : Parser.Reads (Blocks.action s lead) q y z) : Journey q z (cmd s) :=
  ⟨tracks (h.1.verifies q lead e eq) ok,h.2 e eq ok⟩

def Block (allowed : Token → Prop) (env : TypeEnv) (xs : Array Stmt) :=
  ∀ {q : Problem} {top y z}, Blocks.Entry allowed q → q.env = env → Parser.Reads (statements xs top) q y z → Journey q z (cmds xs.toList)

end ViveProofs.Inference.Bodies.Occurrences.Statements
