-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.ControlFlow.Forest

/-! Each enter marker eventually marks its node. All the successors
    of newly marked nodes are marked when the stack drains. Their
    leave markers contribute exactly the new members of the tree. -/
namespace Vive.ControlFlow.Forest

def Marked (seen : Array Bool) (i : Nat) := seen[i]? = some true

theorem index (hit : Marked seen i) : i < seen.size := (Array.getElem?_eq_some_iff.mp hit).1

@[simp] theorem set (hi : pc < seen.size) : Marked (seen.set pc true hi) i ↔ i = pc ∨ Marked seen i := by
  by_cases e : i = pc
  · subst i; simp [Marked]
  · simp [Marked,Array.getElem?_set,e,Ne.symm e]

private theorem push_eq (xs : List Nat) (base : Stack) :
    xs.foldl (fun s d => Int.ofNat d :: s) base = xs.reverse.map Int.ofNat ++ base := by
  induction xs generalizing base with
  | nil => rfl
  | cons v xs ih => simp [List.foldl_cons,ih]

@[simp] theorem entering : Int.ofNat i ∈ push xs pc rest ↔ i ∈ xs ∨ Int.ofNat i ∈ rest := by
  simp [push,push_eq,-Int.ofNat_eq_coe]

@[simp] theorem leaving : Int.negSucc i ∈ push xs pc rest ↔ i = pc ∨ Int.negSucc i ∈ rest := by
  simp [push,push_eq]

structure Report (edges : Graph) (seen : Array Bool) (todo : Stack) (done : List Nat)
    (after : Array Bool) (result : List Nat) : Prop where
  size : after.size = seen.size
  kept : ∀ v, Marked seen v → Marked after v
  entered : ∀ v, Int.ofNat v ∈ todo → Marked after v
  children : ∀ v, ¬Marked seen v → Marked after v → ∀ w ∈ edges[v]!, Marked after w
  finished : ∀ v, v ∈ result ↔ v ∈ done ∨ Int.negSucc v ∈ todo ∨ ¬Marked seen v ∧ Marked after v

private theorem Report.leaving (h : Report edges seen rest (pc::done) after result) :
    Report edges seen (Int.negSucc pc :: rest) done after result := by
  refine ⟨h.size,h.kept,by simpa using h.entered,h.children,?_⟩
  intro v
  simp [h.finished v,or_left_comm,or_assoc]

private theorem Report.again (was : Marked seen pc) (h : Report edges seen rest done after result) :
    Report edges seen (Int.ofNat pc :: rest) done after result := by
  refine ⟨h.size,h.kept,?_,h.children,by simpa using h.finished⟩
  intro v m
  rcases List.mem_cons.mp m with yes | next
  · cases Int.ofNat.inj yes
    exact h.kept _ was
  · exact h.entered _ next

private theorem Report.first (hi : pc < seen.size) (empty : ¬Marked seen pc)
    (h : Report edges (seen.set pc true hi) (push edges[pc]! pc rest) done after result) :
    Report edges seen (Int.ofNat pc :: rest) done after result := by
  have pc_ := h.kept pc (by simp)
  refine ⟨by simpa using h.size,fun v m => h.kept v ((set hi).mpr (.inr m)),?_,?_,?_⟩
  · intro v m
    rcases List.mem_cons.mp m with e | more
    · cases Int.ofNat.inj e
      exact pc_
    · exact h.entered _ (entering.mpr (.inr more))
  · intro v unmarked hit w m
    by_cases e : v = pc
    · subst v; exact h.entered _ (entering.mpr (.inl m))
    exact h.children _ (by simp [unmarked,e]) hit _ m
  intro v
  rw [h.finished]
  by_cases eq : v = pc <;> simp [eq,empty,pc_]

theorem absent (h : seen[pc]? = none) : walk edges seen (Int.ofNat pc :: rest) done = none := by
  rw [walk]
  split <;> simp_all

theorem revisit (h : seen[pc]? = some true) :
    walk edges seen (Int.ofNat pc :: rest) done = walk edges seen rest done := by
  rw [walk]
  split <;> simp_all

theorem begin (h : seen[pc]? = some false) :
    walk edges seen (Int.ofNat pc :: rest) done =
      walk edges (seen.set pc true (Array.getElem?_eq_some_iff.mp h).1) (push edges[pc]! pc rest) done := by
  rw [walk]
  split <;> simp_all

theorem walked (run : walk edges seen todo done = some (after,result)) : Report edges seen todo done after result := by
  fun_induction walk edges seen todo done
  · rw [walk] at run
    cases Option.some.inj run
    exact ⟨rfl,fun _ m => m,by simp,fun _ no yes => (no yes).elim,by simp⟩
  · rename_i ih
    rw [walk] at run
    exact (ih run).leaving
  · rename_i bad
    rw [absent bad] at run; contradiction
  · rename_i eq ih
    rw [revisit eq] at run
    exact (ih run).again eq
  · rename_i eq updated ih
    rw [begin eq] at run
    exact (ih run).first _ (by simp [Marked,eq])

private def pending (todo : Stack) :=
  todo.filterMap fun item => match item with | .negSucc k => some k | _ => none

private theorem pending_push : pending (push xs pc rest) = pc :: pending rest := by
  simp [pending,push,push_eq,List.filterMap_map,Function.comp_def]

/-- A leave marker reserves its vertex as soon as it is seen. -/
private theorem walk_unique (run : walk edges seen todo done = some (after,result))
    (distinct : (pending todo ++ done).Nodup)
    (reserved : ∀ v ∈ pending todo ++ done, Marked seen v) : result.Nodup := by
  fun_induction walk edges seen todo done
  · rw [walk] at run
    cases Option.some.inj run
    exact distinct
  · rename_i ih
    rw [walk] at run
    apply ih run (List.perm_middle.nodup_iff.mpr distinct)
    exact fun v m => reserved v (List.perm_middle.mem_iff.mp m)
  · rename_i bad
    rw [absent bad] at run; contradiction
  · rename_i eq ih
    rw [revisit eq] at run
    exact ih run distinct reserved
  · rename_i eq updated ih
    rw [begin eq] at run
    apply ih run
    · rw [pending_push,List.cons_append,List.nodup_cons]
      exact ⟨fun h => by have := reserved _ h; simp [Marked,eq] at this, distinct⟩
    rw [pending_push,List.cons_append]
    intro v m
    rcases List.mem_cons.mp m with rfl | old
    · simp [updated]
    · simp [updated, reserved _ old]

private theorem last_push : (push xs pc rest).getLast? = (Int.negSucc pc :: rest).getLast? := by
  simp [push,push_eq,List.getLast?_append,List.getLast?_cons]

private theorem walk_first (run : walk edges seen todo done = some (after,result))
    (last : todo.getLast? = some (Int.negSucc root)) : result[0]? = some root := by
  fun_induction walk edges seen todo done
  · contradiction
  · rename_i pc rest ih
    rw [walk] at run
    cases rest with
    | nil => simp [walk] at run; rw [←run.2]; simpa using last
    | cons _ _ => apply ih run; simpa using last
  · rename_i bad
    rw [absent bad] at run; contradiction
  · rename_i pc rest eq ih
    rw [revisit eq] at run
    apply ih run
    cases rest <;> simp_all
  · rename_i pc rest eq updated ih
    rw [begin eq] at run
    apply ih run
    rw [last_push]
    cases rest <;> simp_all

/-- The root finishes last. Each emitted vertex is in bounds, occurs
    once, and has no successors outside the order. -/
structure Rooted (edges : Graph) (root : Nat) (order : List Nat) : Prop where
  first : order[0]? = some root
  unique : order.Nodup
  inside : ∀ pc ∈ order, pc < edges.size
  closed : ∀ pc ∈ order, ∀ dst ∈ edges[pc]!, dst ∈ order

theorem order_spec (run : order? edges root = some order) : Rooted edges root order := by
  obtain ⟨⟨seen,tree⟩,ok,rfl⟩ := Option.map_eq_some.mp run
  have report := walked ok
  have fresh (pc : Nat) : ¬ Marked (Array.replicate edges.size false) pc := by
    simp [Marked,Array.getElem?_replicate]
  have inTree (pc : Nat) : pc ∈ tree ↔ Marked seen pc := by
    simpa [fresh] using report.finished pc
  refine ⟨?_,walk_unique ok (by simp [pending]) (by simp [pending]),?_,?_⟩
  · have inside : root < edges.size := by
      simpa [report.size] using index (report.entered root List.mem_cons_self)
    have h : (Array.replicate edges.size false)[root]? = some false := by simp [inside]
    rw [begin h] at ok
    exact walk_first ok (by simp [last_push])
  · intro pc m
    simpa [report.size] using index ((inTree pc).mp m)
  · intro pc m dst taken
    exact (inTree dst).mpr (report.children pc (fresh pc) ((inTree pc).mp m) dst taken)

def leaves (todo : Stack) := (pending todo).length

@[simp] theorem leaves_push : leaves (push xs pc rest) = leaves rest + 1 := by
  simp [leaves,pending_push]

@[simp] theorem leaves_enter : leaves (Int.ofNat pc :: rest) = leaves rest := rfl
@[simp] theorem leaves_leave : leaves (Int.negSucc pc :: rest) = leaves rest+1 := rfl

/-- The output has one additional vertex for each pending leave
    marker and for each vertex newly entered by the walk. -/
theorem count (run : walk edges seen todo done = some (after,result)) :
    result.length + after.count false = done.length + leaves todo + seen.count false := by
  fun_induction walk edges seen todo done
  · rw [walk] at run
    cases Option.some.inj run
    simp [leaves,pending]
  · rename_i ih
    rw [walk] at run
    have n := ih run
    simp only [List.length_cons,leaves_leave] at n ⊢
    omega
  · rename_i bad
    rw [absent bad] at run; contradiction
  · rename_i eq ih
    rw [revisit eq] at run
    simpa using ih run
  · rename_i eq updated ih
    rw [begin eq] at run
    have less := consumed eq
    have n := ih run
    unfold updated at n
    simp only [leaves_push,leaves_enter] at n ⊢
    omega

def Valid (edges : Graph) := ∀ i < edges.size, ∀ j ∈ edges[i]!, j < edges.size

def Ready (n : Nat) (todo : Stack) := ∀ i, Int.ofNat i ∈ todo → i < n

theorem Ready.tail (ready : Ready n (x :: rest)) : Ready n rest := fun i m => ready i (List.mem_cons_of_mem _ m)

theorem walk_some (valid : Valid edges) (len : seen.size = edges.size) (ready : Ready edges.size todo) :
    (walk edges seen todo done).isSome := by
  fun_induction walk edges seen todo done
  · rw [walk]; rfl
  · rename_i ih
    rw [walk]
    exact ih len ready.tail
  · rename_i bad
    have hi := ready _ List.mem_cons_self
    rw [←len] at hi
    have := Array.getElem?_eq_none_iff.mp bad
    omega
  · rename_i eq ih
    rw [revisit eq]
    exact ih len ready.tail
  · rename_i eq updated ih
    rw [begin eq]
    apply ih (by simpa [updated] using len)
    intro i m
    rcases entering.mp m with child | prior
    · exact valid _ (ready _ List.mem_cons_self) _ child
    · exact ready.tail _ prior

end Vive.ControlFlow.Forest
