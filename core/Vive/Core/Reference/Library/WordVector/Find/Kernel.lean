-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Find.Paths

/-! Induct from the first matching index back to zero. Each preceding
    element takes one checked backedge, keeping the public arguments
    and advancing the index without wraparound. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Find
open Adapter

variable {l : Layout}
open Read (Query)

private def here (q : CheckedProc) (l : Layout) (r : Request) (i : Nat) (stash : Slots) : Machine.Frame :=
  ⟨q,l.pc,l.inst r i.toUInt64 stash⟩

private theorem enter (c : Paths p q l) (r : Request) :
    ∃ saved, Leads p r.policy c.enter.cost.fixed (Machine.frame q (Read.inputs r)) r.mem
      (here q l r 0 saved) r.mem := by
  let d : Sample .setup := ⟨r,0,#[],rfl⟩
  obtain ⟨saved,resume⟩ := c.enter.reaches d
  rw [Layout.interpret] at resume
  exact ⟨saved,resume⟩

private theorem advance (c : Paths p q l) (r : Request) (lt : i < r.vec.position r.key) (old : Slots) :
    ∃ saved, Leads p r.policy c.next.cost.fixed (here q l r i old) r.mem (here q l r (i+1) saved) r.mem := by
  let d : Sample .prior := ⟨r,i,old,lt⟩
  obtain ⟨saved,resume⟩ := c.next.reaches d
  simp only [Layout.siteAt,site,Layout.current,Layout.interpret] at resume
  exact ⟨saved,resume⟩

private def exitCost (c : Paths p q l) := max c.hit.cost.fixed c.miss.cost.fixed

private theorem finish (c : Paths p q l) (r : Request) (saved : Slots) :
    Returns p r.policy (exitCost c) (here q l r (r.vec.position r.key) saved) r.mem true (Query.find.output r) r.mem := by
  let pos := r.vec.position r.key
  by_cases hit : pos < r.vec.len
  · let d : Sample .hit := ⟨r,pos,saved,rfl,hit⟩
    have run := c.hit.runs d
    have ok : r.vec.found r.key = true := decide_eq_true hit
    have final : (env d).slots (out true) = Query.find.output r := by
      simp only [Query.output,Query.answer,ok,↓reduceIte]
      rfl
    simp only [Layout.siteAt,site,Layout.current,final] at run
    exact run.extend (Nat.le_max_left ..)
  · have bound : pos ≤ r.vec.len := r.vec.position_le r.key
    let d : Sample .end_ := ⟨r,pos,saved,rfl,show pos = r.vec.len by omega⟩
    have run := c.miss.runs d
    have no : r.vec.found r.key = false := decide_eq_false hit
    have final : (env d).slots (out false) = Query.find.output r := by
      simp only [Query.output,Query.answer,no,Bool.false_eq_true,↓reduceIte]
      rfl
    simp only [Layout.siteAt,site,Layout.current,final] at run
    exact run.extend (Nat.le_max_right ..)

private theorem loop (c : Paths p q l) (r : Request) (reach : i+n = r.vec.position r.key) (saved : Slots) :
    Returns p r.policy (exitCost c + c.next.cost.fixed*n) (here q l r i saved) r.mem true (Query.find.output r) r.mem := by
  induction n generalizing i saved with
  | zero =>
    have : i = r.vec.position r.key := by omega
    rw [this]
    exact finish c r saved
  | succ n ih =>
    obtain ⟨next,go⟩ := advance c r (show i < r.vec.position r.key by omega) saved
    have rest := ih (i := i+1) (by omega) next
    rw [Nat.mul_succ,show exitCost c + (c.next.cost.fixed*n+c.next.cost.fixed) =
      c.next.cost.fixed+(exitCost c+c.next.cost.fixed*n) by omega]
    exact go rest

def Certificate.cost (c : Certificate p q) : Cost :=
  ⟨c.paths.enter.cost.fixed+exitCost c.paths,c.paths.next.cost.fixed⟩

theorem Certificate.finds (c : Certificate p q) (r : Request) :
    Returns p r.policy (c.cost.bound (r.vec.position r.key)) (Machine.frame q (Read.inputs r)) r.mem
      true (Query.find.output r) r.mem := by
  obtain ⟨saved,atHead⟩ := enter c.paths r
  have done := loop c.paths r (Nat.zero_add _) saved
  simp only [cost,Cost.bound,Nat.add_assoc]
  exact atHead done

end Find

end Vive.Core.Reference.Library.WordVector
