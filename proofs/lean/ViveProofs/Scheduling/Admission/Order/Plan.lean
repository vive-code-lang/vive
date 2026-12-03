-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Fork

namespace ViveProofs.Scheduling.Admission.Order
open Vive.Core Reference

abbrev Watch := String × Nat → Bool

abbrev every : Watch := fun _ => true

/-- A bound on the number of selected gates reachable from a
    procedure's instruction. Each gate owner has a fixed rank. -/
abbrev Rank := String → Nat → Nat

def owners (p : Checked) := (p.procs.filter Parallel.hasGate).map (·.decl.name)

abbrev level (r : Rank) (q : CheckedProc) := r q.decl.name
abbrev activeAt (height limit : Nat) := height = 0 ∨ height = limit
abbrev within (r : Rank) (q : CheckedProc) (pc n : Nat) := pc < q.code.size ∧ activeAt (level r q pc) n

/-- The active callee and its saved caller do not both have a
    route to another launch. -/
abbrev exclusive (r : Rank) (q : CheckedProc) (n : Nat) (name : String) (yes no : Nat) :=
  activeAt (r name 0) n ∧ (r name 0 = 0 ∨ (level r q yes = 0 ∧ level r q no = 0))

abbrev transfers (r : Rank) (q : CheckedProc) (n : Nat) (name : String) (yes no : Nat) :=
  within r q yes n ∧ within r q no n ∧ exclusive r q n name yes no

abbrev returnsTo (r : Rank) (q : CheckedProc) (site : Parallel.Site) (n : Nat) :=
  within r q site.both n ∧ within r q site.leftOnly n ∧ within r q site.rightOnly n ∧ within r q site.neither n

/-- The right arm runs the authored worker. Only the left arm
    may contain further gates, always of strictly lower rank. -/
abbrev separates (r : Rank) (q : CheckedProc) (n : Nat) (site : Parallel.Site) :=
  r site.left.name 0 + 1 = n ∧ r site.right.name 0 = 0 ∧ returnsTo r q site 0

def starts (r : Rank) (q : CheckedProc) (pc : Nat) :=
  match Parallel.site q pc with
  | .ok site => separates r q (level r q pc) site
  | .error _ => False

instance : Decidable (starts r q i) := by unfold starts; split <;> infer_instance

/-- At an intervening fork, further selected gates may occur
    in one arm or in the saved caller. -/
abbrev carries (r : Rank) (q : CheckedProc) (n : Nat) (site : Parallel.Site) :=
  (r site.left.name 0 = 0 ∧ r site.right.name 0 = 0 ∧ returnsTo r q site n) ∨
    (0 < n ∧ returnsTo r q site 0 ∧
      ((r site.left.name 0 = n ∧ r site.right.name 0 = 0) ∨
        (r site.left.name 0 = 0 ∧ r site.right.name 0 = n)))

def passes (r : Rank) (q : CheckedProc) (pc : Nat) :=
  match Parallel.site q pc with
  | .ok site => carries r q (level r q pc) site
  | .error _ => False

instance : Decidable (passes r q i) := by unfold passes; split <;> infer_instance

def crossing (r : Rank) (q : CheckedProc) (pc y n : Nat) (op : Op) (watch : Watch := every) : Prop :=
  match op with
  | .call name .. => exclusive r q (level r q pc) name y n
  | .joinStart =>
    if watch (q.decl.name,pc) then conditional q ∧ level r q pc = level r q 0 ∧ within r q n 0 ∧ starts r q pc
    else within r q n (level r q pc) ∧ passes r q pc
  | _ => True

instance : Decidable (crossing r q pc y n op watch) := by unfold crossing; split <;> infer_instance

def ordinaryOp : Op → Bool
  | .joinStart => false
  | _ => true

def routes (r : Rank) (q : CheckedProc) (pc : Nat) (ins : Instr) (watch : Watch := every) : Prop :=
  match ins with
  | .ret .. | .fault => True
  | .jump dst => within r q dst (level r q pc)
  | .step op y n => (ordinaryOp op → within r q y (level r q pc) ∧ within r q n (level r q pc)) ∧ crossing r q pc y n op watch

instance : Decidable (routes r q pc ins watch) := by unfold routes; split <;> infer_instance

abbrev ordered (r : Rank) (q : CheckedProc) (watch : Watch := every) :=
  0 < q.code.size ∧ ∀ i : Fin q.code.size, routes r q i.val q.code[i.val] watch

structure Plan (p : Checked) (watch : Watch := every) where
  rank : Rank
  valid : ∀ q ∈ p.procs, ordered rank q watch

theorem Plan.rule {plan : Plan p watch} (mem : q ∈ p.procs) (hit : q.code[i]? = some ins) :
    routes plan.rank q i ins watch := by
  obtain ⟨lt,eq⟩ := Array.getElem?_eq_some_iff.mp hit
  rw [←eq]
  exact (plan.valid q mem).2 ⟨i,lt⟩

theorem starts.forks (h : starts r q pc) (ok : Parallel.site q pc = .ok site) :
    separates r q (level r q pc) site := by simpa [starts,ok] using h

theorem starts.cost (h : starts r q pc) : 0 < level r q pc := by
  unfold starts at h
  split at h <;> first | contradiction | (have eq := h.1; omega)

theorem returnsTo.resume (at_ : returnsTo r q site n) (l t : Bool) : within r q (site.continuation l t) n := by
  cases l <;> cases t
  · exact at_.2.2.2
  · exact at_.2.2.1
  · exact at_.2.1
  · exact at_.1

theorem separates.resume (fork : separates r q n site) (l t : Bool) : within r q (site.continuation l t) 0 :=
  returnsTo.resume fork.2.2 l t

theorem passes.forks (h : passes r q pc) (ok : Parallel.site q pc = .ok site) :
    carries r q (level r q pc) site := by simpa [passes,ok] using h

theorem inOwners {p : Checked} {q : CheckedProc} {i : Nat} (mem : q ∈ p.procs) (hit : q.code[i]? = some (.step .joinStart y n)) : q.decl.name ∈ owners p := by
  refine List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨mem,?_⟩,rfl⟩
  unfold Parallel.hasGate
  have here : (.step .joinStart y n : Instr) ∈ q.code := Array.mem_of_getElem? hit
  exact Array.any_eq_true'.mpr ⟨_,here,rfl⟩

end ViveProofs.Scheduling.Admission.Order
