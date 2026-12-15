-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Bulk.Ready

namespace ViveProofs.Renderer.Objects.Bulk
open Vive.C.Objects Vive.C.Objects.Bulk Machine

theorem atom_step (hit : Group.lookup c f.label = some (.atom b)) :
    coldStep c base f = (b.eval c.worker.vars f.slots f.heap base).getD .undefined := by
  simp only [coldStep,Group.step,hit,Group.perform,id_eq]
  cases (b.eval c.worker.vars f.slots f.heap base).getD .undefined <;> rfl

theorem local_step (hit : Group.lookup c f.label = some (.local_ b)) :
    coldStep c base f = ((b.eval c.worker.vars f.slots [] base f.heap).map Status.running).getD .undefined := by
  simp only [coldStep,Group.step,hit,Group.perform,id_eq,List.map_nil]
  cases b.eval c.worker.vars f.slots [] base f.heap <;> rfl

private theorem eval_noFault (b : Block) :
    b.eval vars cells heap base ≠ some (.fault s m) := by
  cases b <;> simp [Block.eval,Machine.fragment,Option.bind_eq_some,Option.map_eq_some]

theorem step_noFault (p : Pair h c) : coldStep c base f ≠ .fault s m := by
  have valid := p.plain f.label
  cases hit : Group.lookup c f.label with
  | none => simp [coldStep,Group.step,hit,Group.perform,Group.Next.visible]
  | some stmt =>
    cases stmt with
    | call | fault => simp [Plain,hit] at valid
    | product move _ =>
      simp only [coldStep,Group.step,hit,Group.perform]
      cases Group.product move f.slots <;> simp [Group.Next.visible]
    | local_ b =>
      rw [local_step hit]
      cases b.eval c.worker.vars f.slots [] base f.heap <;> simp
    | atom b =>
      rw [atom_step hit]
      cases e : b.eval c.worker.vars f.slots f.heap base with
      | none => simp
      | some status => exact fun eq => eval_noFault b (e.trans (congrArg some eq))

theorem noFault (p : Pair h c) : Bulk.cold c base n f ≠ .fault s m := by
  induction n generalizing f with
  | zero => simp [Bulk.cold,iterate]
  | succ n ih =>
    rw [Bulk.cold,iterate]
    cases e : coldStep c base f with
    | running => exact ih
    | returned | undefined => simp
    | fault => exact (step_noFault p e).elim

theorem follow (go : Bulk.cold c base k f = .running w) (n) :
    Bulk.cold c base (k+n) f = Bulk.cold c base n w := by
  induction k generalizing f with
  | zero => cases go; simp
  | succ k ih =>
    simp only [Nat.succ_add,Bulk.cold,iterate] at go ⊢
    cases e : coldStep c base f <;> simp only [e] at go ⊢
    · exact ih go
    all_goals cases go

theorem Safe.after {p : Pair h c} (ok : Safe p base f) (go : Bulk.cold c base k f = .running w) :
    Safe p base w := by
  refine ⟨?_,?_⟩
  · intro n; rw [← follow go]; exact ok.1 _
  · intro n v at_ label
    exact ok.2 _ v ((follow go n).trans at_) label

theorem Path.trans (a : Path c base f g) (b : Path c base g h) : Path c base f h := by
  obtain ⟨i,first⟩ := a
  obtain ⟨j,last⟩ := b
  exact ⟨i+j,(follow first j).trans last⟩

private theorem reaches (path : Reaches c stmt label)
    (end_ : ∀ l, Group.lookup c l = some stmt → coldStep c base ⟨l,s,m⟩ = result) :
    ∃ n, Bulk.cold c base n ⟨label,s,m⟩ = result := by
  induction path with
  | here hit =>
    refine ⟨1,?_⟩
    cases result <;> simp [Bulk.cold,iterate,end_ _ hit]
  | jump hit _ ih =>
    obtain ⟨n,done⟩ := ih
    exact ⟨n+1,by simpa [Bulk.cold,iterate,atom_step (f := ⟨_,s,m⟩) hit,Block.eval] using done⟩

theorem walk (path : Reaches c (.atom b) label) (eval_ : b.eval c.worker.vars s m base = some result) :
    ∃ n, Bulk.cold c base n ⟨label,s,m⟩ = result := by
  apply reaches path
  intro l hit
  rw [atom_step (f := ⟨l,s,m⟩) hit,eval_]
  rfl

theorem walkLocal (path : Reaches c (.local_ b) label) (eval_ : b.eval c.worker.vars s [] base m = some end_) :
    Path c base ⟨label,s,m⟩ end_ := by
  apply reaches path
  intro l hit
  rw [local_step (f := ⟨l,s,m⟩) hit,eval_]
  rfl

end ViveProofs.Renderer.Objects.Bulk
