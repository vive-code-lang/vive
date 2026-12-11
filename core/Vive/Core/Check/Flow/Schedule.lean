-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Demand

/-! The pending stream keeps transient inputs at its front. One
    can also wait behind an immediately terminating refusal. Thus
    each queued transient input is still its issuer's current demand
    when the checker processes it, including on cyclic graphs. -/
namespace Vive.Core.Check.Flow

private def Saved (c : Config) (q : List Edge) := ∀ e ∈ q, retains c e.1

private inductive Prompt (c : Config) : List Edge → Prop where
  | nil : Prompt c []
  | immediate (h : Saved c tail) : Prompt c (head::tail)
  | delayed (stop : targets c head.1 = []) (h : Saved c tail) : Prompt c (head::next::tail)

private theorem Saved.prompt (ok : Saved c q) : Prompt c q := by
  cases q with
  | nil => exact .nil
  | cons => exact .immediate (fun _ h => ok _ (List.mem_cons_of_mem _ h))

private theorem Prompt.pop (ok : Prompt c (head::tail)) : Prompt c tail := by
  cases ok with
  | immediate h => exact h.prompt
  | delayed _ h => exact .immediate h

private theorem Prompt.terminal (ok : Prompt c (head::tail)) (transient : ¬Saved c tail) :
    targets c head.1 = [] := by
  cases ok with
  | immediate h => contradiction
  | delayed stop _ => exact stop

private theorem priority_stop (h : targets c e.1 = []) : priority c e = 0 := by
  cases h' : c.code[e.1]! with
  | ret | fault => simp [priority,Config.rank,h']
  | jump => simp [targets,enabled,h'] at h
  | step op _ _ => by_cases q : c.possible e.1 op <;> simp [targets,enabled,h',q] at h

private theorem arrange_head (front : priority c a = 0) :
    arrange c (a :: xs) ys = a :: arrange c xs ys := by
  change [a].merge (arrange c xs ys) (Analysis.Worklist.Ordered.before (priority c)) = _
  cases arrange c xs ys <;> simp [Analysis.Worklist.Ordered.before,front]

private theorem Saved.arranged (ok : Saved c (xs ++ ys)) : Saved c (arrange c xs ys) :=
  fun e h => ok e ((arrange_perm ..).mem_iff.mp h)

private theorem Prompt.first (ok : Saved c (xs ++ ys)) : Prompt c (arrange c (a::xs) ys) := by
  by_cases keep : retains c a.1
  · have all : Saved c ((a::xs) ++ ys) := List.forall_mem_cons.mpr ⟨keep,ok⟩
    exact all.arranged.prompt
  rw [arrange_head (by simp [priority,Config.rank,keep])]
  exact .immediate ok.arranged

private theorem Prompt.issue (route : Routes c) (src : Reaches c pc) (q : Prompt c ((pc,recv)::rest))
    (send : Issues c pc next children) : Prompt c (arrange c children rest) := by
  have steps : targets c pc = children.map Prod.fst := send.enabled.symm
  by_cases retained : Saved c rest
  case neg =>
    have no := q.terminal retained
    rw [steps] at no
    have eq : children = [] := by simpa using no
    rw [eq]; exact q.pop
  have count := targets_length c pc
  rw [steps,List.length_map] at count
  cases children with
  | nil => exact q.pop
  | cons first children =>
    cases children with
    | nil => exact Prompt.first retained
    | cons second children =>
      have nil : children = [] := by simpa using count
      subst children
      by_cases h : retains c second.1
      · exact Prompt.first (List.forall_mem_cons.mpr ⟨h,retained⟩)
      have done := route.delayed src steps h
      rw [arrange_head (priority_stop done),arrange_head (by simp [priority,Config.rank,h])]
      exact .delayed done retained

structure Scheduled (c : Config) (seed : Payload) (q : List Edge) (s : Arrivals) : Prop where
  visited : ReachedTable c s
  pending : ∀ e ∈ q, Reaches c e.1
  prompt : Prompt c q
  fresh : ∀ e ∈ q, ¬retains c e.1 → Demand c seed s e

theorem Scheduled.start : Scheduled c seed [(0,seed)] absent := by
  refine ⟨by simp [ReachedTable,absent],by simpa using (Reaches.entry : Reaches c 0),.immediate (by simp [Saved]),?_⟩
  intro e h _
  cases List.mem_singleton.mp h
  exact .entry

theorem Scheduled.move (route : Routes c) (move : Move c a t b u) (order : Scheduled c seed a t) :
    Scheduled c seed b u := by
  cases move with
  | skip =>
    exact ⟨order.visited,fun _ h => order.pending _ (List.mem_cons_of_mem _ h),order.prompt.pop,
      fun _ h => order.fresh _ (List.mem_cons_of_mem _ h)⟩
  | @issue pc t recv next children rest _ send =>
    have root : Reaches c pc := order.pending _ List.mem_cons_self
    refine ⟨?_,?_,order.prompt.issue route root send,?_⟩
    · intro ix v h
      by_cases eq : pc = ix
      · exact eq ▸ root
      simp [install,eq] at h
      exact order.visited ix v h
    · intro e mem
      rcases List.mem_append.mp ((arrange_perm ..).mem_iff.mp mem) with h | h
      · exact .step root (send.target _ h)
      exact order.pending _ (List.mem_cons_of_mem _ h)
    intro e mem transient
    rcases List.mem_append.mp ((arrange_perm ..).mem_iff.mp mem) with h | h
    · exact .sent (by simp [install]) send h
    have terminal := order.prompt.terminal (fun all => transient (all e h))
    exact (order.fresh _ (List.mem_cons_of_mem _ h) transient).terminal terminal

theorem maintain_scheduled (route : Routes c) (P : List Edge → Arrivals → Prop)
    (run : Analysis.Worklist.Run (visit c summary) [(0,seed)] (empty c.code.size) history (.ok out))
    (start : P [(0,seed)] absent)
    (step : ∀ a t b u, Scheduled c seed a t → Move c a t b u → P a t → P b u) :
    P [] (latest c history) := by
  have all := maintain_inputs (fun q table => Scheduled c seed q table ∧ P q table) run
    ⟨Scheduled.start,start⟩ (fun _ _ _ _ move ⟨s,h⟩ => ⟨s.move route move,step _ _ _ _ s move h⟩)
  exact all.2

end Vive.Core.Check.Flow
