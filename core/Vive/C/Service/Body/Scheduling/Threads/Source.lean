-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Threads.Spawning
import Vive.C.Service.Body.Scheduling.Threads.Generations

/-!
# Following a joined handle to its C creation site

Every handle in the creation sequence originated at an actual
selected fork statement with a successful startup decision.
The parent, right captures and origin label identify that same
statement at join, even if the frame address has been reused.
-/
namespace Vive.C.Service.Body.Scheduling.Threads

theorem create_path (hit : (choose s p b).action = .create h) : (choose s p b).path = p := by
  unfold choose at hit ⊢
  dsimp only at hit ⊢
  split at hit
  · contradiction
  · split at hit <;> contradiction
  · split at hit <;> simp_all

theorem Follows.created (rule : Follows defs s e t) (case_ : e.action = .create key) (pthread : key.parallel) :
    Created s e.path key ∧ Known defs key.saved := by
  have src := rule.declared
  simp only [case_,boundTo] at src
  obtain ⟨i,b,rfl⟩ := rule.selected
  exact ⟨by rw [mark,create_path case_]; exact (issued case_ pthread).2,of_decide_eq_true src⟩

theorem History.occurs (hist : History defs s es t) (mem : e ∈ es) :
    ∃ a b, Follows defs a e b := by
  induction hist with
  | done => contradiction
  | next _ rule _ ih =>
    rcases List.mem_cons.mp mem with rfl | seen
    · exact ⟨_,_,rule⟩
    · exact ih seen

private theorem unguard {e : Event} (hit : arrival .frame (e.use p) = some h) :
    e.path = p ∧ e.action = .create h := by
  cases act : e.action <;> by_cases same : e.path = p <;> simp_all [Event.use,arrival,Action.fatal]

theorem present (mem : key ∈ handles p .frame es) :
    key.parallel ∧ ∃ e ∈ es, e.path = p ∧ e.action = .create key := by
  obtain ⟨incoming,spawn_⟩ := List.mem_filter.mp mem
  obtain ⟨e,mem,hit⟩ := List.mem_filterMap.mp incoming
  exact ⟨spawn_,e,mem,unguard hit⟩

theorem Recorded.birth (hist : Recorded defs input cfg pick n es t) (mem : key ∈ handles p .frame es) :
    ∃ s, Created s p key ∧ Known defs key.saved := by
  obtain ⟨_,_,_,run⟩ := hist
  obtain ⟨spawn_,e,member,rfl,create⟩ := present mem
  obtain ⟨_,_,step⟩ := run.occurs member
  exact ⟨_,step.created create spawn_⟩

theorem Recorded.join_origin (hist : Recorded defs input cfg pick n (past ++ e::future) t)
    (join : e.action = .retire key l r) (pthread : key.parallel) :
    ∃ born ∈ past, born.path = e.path ∧ born.action = .create key ∧ ∃ s, Created s e.path key ∧ Known defs key.saved := by
  have issued := hist.matched (p := e.path) (by simpa [Event.use] using join) pthread .frame
  have earlier := List.mem_of_getElem? issued
  obtain ⟨_,born,mem,eq,action⟩ := present earlier
  obtain ⟨_,_,_,run⟩ := hist
  obtain ⟨_,_,step⟩ := run.occurs (List.mem_append_left _ mem)
  obtain ⟨here,known⟩ := step.created action pthread
  exact ⟨born,mem,eq,action,_,eq ▸ here,known⟩

theorem Follows.trampoline (rule : Follows defs s e t) (arrive : e.action = .enter key true)
    (capture_ : key.saved.capture = some args) :
    ∃ scope left right child, s.1.locate e.path = some (.joined scope left right) ∧ holding s e.path scope = key ∧
      scope.right = some args ∧ scope.rightInput defs s.2 args = some child ∧
      t.1.locate (e.path ++ [true]) = some (.active child.toThread .effect) ∧ t.2 = child.world := by
  have lease := rule.leases e.path
  simp only [Event.use,true_or,if_true,arrive,Action.valid] at lease
  cases old : atPath s e.path with
  | none => rw [old] at lease; cases lease
  | some presence =>
    rw [old] at lease
    obtain ⟨scope,l,r,here,rfl⟩ := site old
    have same : holding s e.path scope = key := lease.1
    have reserved : scope.right = some args := by rw [←same] at capture_; exact capture_
    obtain ⟨a,ok,there,memory⟩ := rule.entered arrive
    simp only [actualEntry,here,bind,Option.bind,if_true] at ok
    obtain ⟨⟨x,y⟩,run,rfl⟩ := Option.map_eq_some'.mp ok
    exact ⟨scope,l,r,_,here,same,reserved,Scope.captured_right run reserved,there,memory⟩

theorem Recorded.active (hist : Recorded defs input cfg pick n es t) (has : Threads.live t p = some key) (pthread : key.parallel) :
    ∃ s, Created s p key ∧ Known defs key.saved := by
  obtain ⟨item,current,rfl⟩ := Option.map_eq_some'.mp has
  have open_ : t.1 ≠ .exit 70 := by
    intro exit_
    have miss := ended (p := p) (s := t) (by rw [exit_]; rfl)
    rw [miss] at current
    cases current
  apply hist.birth
  rw [(hist.path p).handles (hist.normal open_),current]
  simp [outstanding,owing,Point.begun,pthread]

end Vive.C.Service.Body.Scheduling.Threads
