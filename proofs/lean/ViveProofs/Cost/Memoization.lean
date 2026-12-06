-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Worklist
import ViveProofs.Cost.Worklist

/-! Source admission can keep a frame only at instructions with multiple
    incoming edges. A retained site spends precision on every expansion.
    At a site with one predecessor the visits already issued cannot
    exceed the prior expansions of that predecessor. This argument
    works on every execution prefix, including visits around a cycle. -/
namespace ViveProofs.Cost.Memoization

open Vive.Analysis.Worklist (Front Run Visitor)
open Worklist (weight)

variable {α σ : Type}

/-- The static outgoing edges retain multiplicity. The dynamic visit
    can suppress a refusal or omit a repeated target. -/
structure Graph (α σ : Type) where
  size : Nat
  targets : Nat → List Nat
  pc : α → Nat
  keeps : Nat → Bool
  rank : σ → Nat → Nat
  height : Nat
  valid : α → Prop
  state : σ → Prop

namespace Graph

variable (g : Graph α σ)

def seed (i : Nat) := if i = 0 then 1 else 0

def incoming (target source : Nat) := (g.targets source).count target

def fanout (pc : Nat) := (g.targets pc).length

def growth (pc : Nat) := g.fanout pc - 1

def total (price : Nat → Nat) := weight price (List.range g.size)

/-- The synthetic entry counts as an incoming edge to PC zero. -/
def Sparse := ∀ i < g.size, g.keeps i = false → seed i + g.total (g.incoming i) ≤ 1

def Ready (x : α) := g.pc x < g.size ∧ g.valid x

structure Sends (pc : Nat) (before : σ) (children : List α) (after : σ) : Prop where
  valid : g.state after
  ready : ∀ y ∈ children, g.Ready y
  selected : (children.map g.pc).Sublist (g.targets pc)
  strict : g.keeps pc → g.rank after pc < g.rank before pc
  other : ∀ j, j ≠ pc → g.rank after j ≤ g.rank before j

/-- A successful visitor either skips the head or issues the selected
    continuations with the pending tail in any order. A rejected visit halts. -/
def Conforms (visit : Visitor α σ) := ∀ x rest s pending t, g.Ready x → g.state s →
  visit x rest s = .ok (pending,t) →
    (pending = rest ∧ t = s) ∨ ∃ sent, pending.Perm (sent ++ rest) ∧ g.Sends (g.pc x) s sent t

end Graph

open Graph (seed)

variable {g : Graph α σ} {todo : List α} {past : List Nat} {s : σ} {visit : Visitor α σ}

/-- `past` lists the sites that have expanded, newest first. The queue
    plus past expansions can be charged to the initial input and the
    potential outgoing edges of earlier expansions. Skips consume work
    from the queue without adding any outgoing edges. -/
private structure Progress (g : Graph α σ) (past : List Nat) (todo : List α) (s : σ) : Prop where
  reached : ∀ i ∈ past, i < g.size
  valid : g.state s
  ready : ∀ x ∈ todo, g.Ready x
  spent : ∀ i, past.count i ≤ g.height
  reserve : ∀ i, g.keeps i → past.count i + g.rank s i ≤ g.height
  possible : ∀ i, past.count i + (todo.map g.pc).count i ≤ seed i + weight (g.incoming i) past

private theorem start (entry : g.pc x = 0) (ready : g.Ready x) (valid : g.state s)
    (bounded : ∀ i, g.keeps i → g.rank s i ≤ g.height) : Progress g [] [x] s := by
  refine ⟨by simp,valid,by simpa,by simp,by simpa,?_⟩
  intro i
  by_cases eq : i = 0 <;> simp [seed,entry,List.count_cons,eq,eq_comm]

private theorem Progress.cost (h : Progress g past todo s) (price : Nat → Nat) :
    weight price past ≤ g.height * g.total price :=
  Worklist.copies g.height (fun i mem _ => ⟨List.mem_range.mpr (h.reached i mem),h.spent i⟩)

private theorem Progress.skip (h : Progress g past (x::todo) s) : Progress g past todo s := by
  refine ⟨h.reached,h.valid,(List.forall_mem_cons.mp h.ready).2,h.spent,h.reserve,?_⟩
  intro i
  have before := h.possible i
  simp only [List.map_cons,List.count_cons] at before
  omega

/-- A transient site requires no stored input. Its queued occurrences
    have already been paid for by its unique predecessor or by entry. -/
private theorem Progress.transient (h : Progress g past (x::todo) s)
    (ok : g.Sparse) (pos : 0 < g.height) (forget : g.keeps (g.pc x) = false) :
    past.count (g.pc x) < g.height := by
  have supply := ok _ (h.ready x List.mem_cons_self).1 forget
  have budget := Nat.mul_le_mul_left g.height supply
  have first := Nat.mul_le_mul_right (seed (g.pc x)) pos
  have input := h.possible (g.pc x)
  have used := h.cost (g.incoming (g.pc x))
  simp only [Nat.mul_add,Nat.mul_one] at budget
  simp only [Nat.one_mul] at first
  simp only [List.map_cons,List.count_cons_self] at input
  omega

private theorem Progress.send (h : Progress g past (x::todo) s) (ok : g.Sparse) (pos : 0 < g.height)
    (move : g.Sends (g.pc x) s ys t) : Progress g (g.pc x :: past) (ys ++ todo) t := by
  have initial := List.forall_mem_cons.mp h.ready
  refine ⟨List.forall_mem_cons.mpr ⟨initial.1.1,h.reached⟩,move.valid,
    List.forall_mem_append.mpr ⟨move.ready,initial.2⟩,?_,?_,?_⟩
  · intro i
    by_cases same : g.pc x = i
    · subst i
      rw [List.count_cons_self]
      by_cases keep : g.keeps (g.pc x)
      · have a := move.strict keep
        have b := h.reserve _ keep
        omega
      exact h.transient ok pos (Bool.eq_false_iff.mpr keep)
    rw [List.count_cons_of_ne same]
    exact h.spent i
  · intro i retained
    have b := h.reserve i retained
    by_cases same : g.pc x = i
    · subst i
      rw [List.count_cons_self]
      have lt := move.strict retained
      omega
    rw [List.count_cons_of_ne same]
    have le := move.other i (Ne.symm same)
    omega
  · intro i
    have count := (move.selected.count_le i)
    have prior := h.possible i
    simp only [List.map_append,List.map_cons,List.count_cons,List.count_append,Worklist.weight_cons,
      Graph.incoming] at prior ⊢
    omega

/-- Charges for future emissions and inputs already pending. -/
private def remaining (g : Graph α σ) (past : List Nat) (todo : List α) (price : Nat → Nat) :=
  todo.length + (g.height * g.total price - weight price past)

private theorem Progress.reorder (h : Progress g past xs s) (order : ys.Perm xs) :
    Progress g past ys s := {
  h with
  ready := fun x hit => h.ready x (order.mem_iff.mp hit)
  possible := fun i => by rw [(order.map g.pc).count_eq]; exact h.possible i }

private theorem Progress.next (h : Progress g past (x::todo) s) (ok : g.Sparse) (pos : 0 < g.height)
    (local_ : g.Conforms visit) (result : visit x todo s = .ok (pending,t)) :
    ∃ used, Progress g used pending t ∧
      remaining g used pending g.fanout < remaining g past (x::todo) g.fanout ∧
      remaining g used pending g.growth ≤ remaining g past (x::todo) g.growth := by
  rcases local_ _ _ _ _ _ (h.ready x List.mem_cons_self) h.valid result with ⟨rfl,rfl⟩ | ⟨ys,order,moved⟩
  · exact ⟨_,h.skip,by simp [remaining],by simp [remaining]⟩
  have sent := h.send ok pos moved
  have bound := moved.selected.length_le
  rw [List.length_map] at bound
  change ys.length ≤ g.fanout (g.pc x) at bound
  have time := sent.cost g.fanout
  have space := sent.cost g.growth
  have size := order.length_eq
  refine ⟨_,sent.reorder order,?_,?_⟩ <;>
    simp only [remaining,Worklist.weight_cons,List.length_cons,List.length_append,Graph.growth] at * <;>
    omega

private theorem finish {past : List Nat} {todo : List α} {s : σ} (inv : Progress g past todo s) (ok : g.Sparse) (pos : 0 < g.height)
    (local_ : g.Conforms visit) : ∃ history out, Run visit todo s history out ∧
      history.length ≤ remaining g past todo g.fanout ∧
      ∀ front ∈ history, front.rest.length + 1 ≤ remaining g past todo g.growth := by
  cases todo with
  | nil => exact ⟨_,_,.empty,by simp,by simp⟩
  | cons x xs =>
    have room : xs.length + 1 ≤ remaining g past (x::xs) g.growth := by simp [remaining]
    cases result : visit x xs s with
    | error why => exact ⟨_,_,.failed result,by simp [remaining]; omega,by simpa⟩
    | ok pair =>
      obtain ⟨pending,t⟩ := pair
      obtain ⟨used,next,lt,space⟩ := inv.next ok pos local_ result
      obtain ⟨hist,out,tail,count,width⟩ := finish next ok pos local_
      exact ⟨_,_,.step result tail, by simp only [List.length_cons]; omega,
        List.forall_mem_cons.mpr ⟨room,fun f hf => Nat.le_trans (width f hf) space⟩⟩
termination_by remaining g past todo g.fanout

/-- Each possible outgoing edge can be issued at most `height` times.
    Only fanout beyond the first successor can grow the pending list.
    The theorem includes the terminal rejection or accepted state. -/
theorem bounded (ok : g.Sparse) (pos : 0 < g.height) (local_ : g.Conforms visit)
    (entry : g.pc x = 0) (ready : g.Ready x) (valid : g.state s)
    (rank : ∀ i, g.keeps i → g.rank s i ≤ g.height) :
    ∃ history, Run visit [x] s history (Vive.Analysis.Worklist.run [x] s visit) ∧
      history.length ≤ 1 + g.height * g.total g.fanout ∧
      ∀ front ∈ history, front.rest.length + 1 ≤ 1 + g.height * g.total g.growth := by
  obtain ⟨hist,out,run,time,space⟩ := finish (start entry ready valid rank) ok pos local_
  rw [run.result]
  exact ⟨hist,run,time,space⟩

/-- The same transition conditions preserve the shape of every state
    that the traversal handles, including the returned state on success. -/
theorem states (local_ : g.Conforms visit) (start : g.state s) (ready : ∀ x ∈ todo, g.Ready x)
    (run : Run visit todo s history out) :
    (∀ f ∈ history, g.state f.state ∧ ∀ x ∈ f.input :: f.rest, g.Ready x) ∧
      (∀ t, out = .ok t → g.state t) := by
  induction run with
  | empty => simp [start]
  | failed bad => simp only [List.forall_mem_singleton]; exact ⟨⟨start,ready⟩,by simp⟩
  | step ok run ih =>
    obtain ⟨current,others⟩ := List.forall_mem_cons.mp ready
    have step := local_ _ _ _ _ _ current start ok
    have more := match step with
      | .inl ⟨a,b⟩ => ih (b.symm ▸ start) (a.symm ▸ others)
      | .inr ⟨_,order,sent⟩ => ih sent.valid (fun x mem =>
          List.forall_mem_append.mpr ⟨sent.ready,others⟩ x (order.mem_iff.mp mem))
    exact ⟨List.forall_mem_cons.mpr ⟨⟨start,ready⟩,more.1⟩,more.2⟩

end ViveProofs.Cost.Memoization
