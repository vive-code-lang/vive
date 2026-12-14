-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Algebra.Selection

/-! Only the left input can supply a shared representative. The cursor
    returned by a miss or visit close is ready for the next step. -/
namespace Vive.Core.Reference.Library.WordSet.Algebra.Cursor
variable {K : Type} [Key K] [QueryKey K] [DecidableEq K]
def edge (x : Cursor K) : Edge.Input := ⟨x.source,x.right.owner,x.mode⟩
theorem starts (p : Relation.Pair K) (m : Mode) :
    let x := begin_ p m
    (Edge.start m x.edge).out=#[none,none,some x.token] ∧
    x.pending=p.left.items.filter x.accepts ++
      (if m.both then p.right.items.filter (fun k => !(Relation.includes p.left k)) else []) :=
  ⟨rfl,rfl⟩
theorem closes (x : Cursor K) :
    (Edge.close x.edge).out=#[none,some x.inputs.1.owner,some x.inputs.2.owner] := by
  simp only [Edge.close,edge,inputs,Edge.Input.call,source,Table.physical_owner]
  split <;> rfl
theorem active (x : Cursor K) : x.source.hit.2.isSome=x.live := by
  rw [x.physical];simp [live]
theorem resumes (x : Cursor K) (h : x.live) :
    let v : Edge.Held := ⟨x.edge,x.active.trans h⟩
    (Edge.resume v).out=#[none,some x.advance.token] := by
  simp only [Edge.resume,edge,Edge.Input.call,next];rfl

private theorem stopped (x : Cursor K) : ¬ x.run.1.again := by
  induction x using run.induct with
  | case1 x h ih => rw [repeats h];exact ih
  | case2 x h => rw [finishes h];exact h

theorem exhausted (x : Cursor K) (miss : ¬x.visit.hit) :
    let y := x.run.1
    x.visit.output=y.advance.token ∧ y.advance.pos=y.left.top ∧ y.advance.pending=[] := by
  let y := x.run.1
  have no : ¬y.live := miss
  have end_ : ¬y.mode.both := by simpa [again,no] using (show ¬y.again from stopped x)
  have n : y.stop=y.left.top := by
    have a := y.bound
    have e := SetScan.exhausted y.rest (absent no)
    change y.hit.1=(y.left.slots.drop y.pos).length at e
    rw [List.length_drop] at e
    unfold stop Table.top at *;omega
  change y.output=y.advance.token ∧ y.advance.pos=y.left.top ∧ y.advance.pending=[]
  refine ⟨?_,n,?_⟩
  · simp only [output,SetScan.Request.visit,physical,absent no,next];rfl
  · simp [pending,advance,rest,n,Table.top,end_,values]

theorem distinct [Relation.Laws K] (x : Cursor K) :
    x.pending.Pairwise (fun a b => ¬QueryKey.same a b) := by
  let diff := fun a b : K => ¬QueryKey.same a b
  have keys (t : Table K) (v : QueryKey.valid t) : t.items.Pairwise diff := by
    apply List.Pairwise.imp_of_mem _ (QueryKey.full v).unique
    intro a b ma mb ne eq
    exact ne (((QueryKey.agrees v b a ma).mp eq).trans
      ((QueryKey.agrees v b b mb).mp (Relation.Laws.same.refl b)).symm)
  have part : List.Sublist ((values x.rest).filter x.accepts) x.left.items :=
    List.filter_sublist.trans ((List.drop_sublist x.pos x.left.slots).filterMap id)
  have left := List.Pairwise.sublist part (keys x.left x.leftOK)
  unfold pending
  split
  · refine List.pairwise_append.mpr ⟨left,List.Pairwise.sublist List.filter_sublist (keys x.right x.rightOK),?_⟩
    intro a ma b mb eq
    have live := (Relation.matched x.leftOK b).mpr ⟨a,part.subset ma,eq⟩
    simpa [live] using (List.mem_filter.mp mb).2
  · rw [List.append_nil];exact left
end Vive.Core.Reference.Library.WordSet.Algebra.Cursor
