-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Effects.Actors

/-! Relate single-instruction interleavings to the smaller state space
    searched by the progress checker. Only actor-local steps can be late. -/
namespace Vive.Core.Effects.Progress
open Analysis.Reachable

variable {C : Type} {m : Network C}

/-- A literal trace can stop anywhere inside an actor's silent segment. -/
inductive Delayed (m : Network C) : Cursor C → Cursor C → Prop
  | same : Delayed m c c
  | path (start : m.head a = .silent xs)
      (walk : Reach [a] (quiet m) b) (now : m.head b = .silent (j::rest)) :
      Delayed m (.run a) (.run b)

theorem Delayed.same_event (h : Delayed m u v) : m.event? u = m.event? v := by
  cases h with
  | same => rfl
  | path start _ now => simp [Network.event?,start,now]

abbrev Matched (m : Network C) := Related (Delayed m)

structure Tracks (m : Network C) (front actual : World C) : Prop where
  same : front.resources = actual.resources
  actors : Matched m front.actors actual.actors

theorem Matched.refl (xs : Actors C) : Matched m xs xs := by
  induction xs with
  | nil => exact .nil
  | cons x _ ih => cases x; exact .cons .same ih

theorem Tracks.refl (w : World C) : Tracks m w w := ⟨rfl,.refl _⟩

theorem Matched.done (h : Matched m xs ys) (picked : ys.lookup who = some (.done b d)) :
    xs.lookup who = some (.done b d) := by
  obtain ⟨c,hit,_,later,_⟩ := h.at picked
  cases later
  exact hit

theorem Tracks.update (h : Tracks m u v) (id : Actor) (c : Cursor C) :
    Tracks m (Progress.update u id c) (Progress.update v id c) :=
  ⟨h.same,h.actors.set .same id⟩

theorem Tracks.spawn (h : Tracks m u v) (id : Actor) (pc l r : C) :
    Tracks m (Progress.spawn u id pc l r) (Progress.spawn v id pc l r) :=
  ⟨h.same,.cons .same (.cons .same (h.actors.set .same id))⟩

theorem Tracks.resume (h : Tracks m u v) (id : Actor) (pc : C) :
    Tracks m (Progress.resume u id pc) (Progress.resume v id pc) :=
  ⟨h.same,(h.actors.filter (fun a => a != id ++ [true] && a != id ++ [false])).set .same id⟩

theorem Matched.equal_or_running (h : Matched m xs ys) :
    xs = ys ∨ ∃ who b j js, (who,.run b) ∈ ys ∧ m.head b = .silent (j::js) := by
  induction h with
  | nil => exact .inl rfl
  | cons delay _ ih =>
    cases delay with
    | path _ _ running => exact .inr ⟨_,_,_,_,List.mem_cons_self,running⟩
    | same =>
      rcases ih with rfl | ⟨who,b,j,js,mem,running⟩
      · exact .inl rfl
      · exact .inr ⟨who,b,j,js,List.mem_cons_of_mem _ mem,running⟩

/-- Ordinary scheduling takes a single local edge. Provider transitions
    modify the shared state. Starting a fork and resuming after both exits
    are scheduler actions too. There is no fairness hypothesis. -/
inductive Step (m : Network C) (w : World C) : World C → Prop where
  | localStep (picked : w.actors.lookup who = some (.run pc))
      (head : m.head pc = .silent edges) (take : k ∈ edges) :
      Step m w (update w who (.run k))
  | act (picked : w.actors.lookup who = some (.run pc))
      (head : m.head pc = .act e y n)
      (replies : event w.resources who e = .ok outcomes) (take : (ok,r) ∈ outcomes) :
      Step m w (update {w with resources := r} who (.run (if ok then y else n)))
  | launch (picked : w.actors.lookup who = some (.run pc))
      (head : m.head pc = .fork l r k) : Step m w (spawn w who pc l r)
  | refuse (picked : w.actors.lookup who = some (.run pc))
      (head : m.head pc = .fork l r k) : Step m w (update w who (.run k))
  | retire (picked : w.actors.lookup who = some (.run pc))
      (head : m.head pc = .ret ok) : Step m w (update w who (.done ok pc))
  | rejoin (picked : w.actors.lookup who = some (.join pc))
      (left : w.actors.lookup (who ++ [true]) = some (.done a l))
      (right : w.actors.lookup (who ++ [false]) = some (.done b r))
      (returned : m.resume pc a l b r = .ok k) : Step m w (resume w who k)

/-- Count the interaction boundaries in a literal schedule. An actor-local
    edge takes one instruction and contributes zero interactions. -/
inductive Interactions {w : World C} : {v : World C} → Step m w v → Nat → Prop where
  | localStep (pick : _) (head : _) (take : _) : Interactions (.localStep pick head take) 0
  | act (pick : _) (head : _) (replies : _) (take : _) : Interactions (.act pick head replies take) 1
  | launch (pick : _) (head : _) : Interactions (.launch pick head) 1
  | refuse (pick : _) (head : _) : Interactions (.refuse pick head) 1
  | retire (pick : _) (head : _) : Interactions (.retire pick head) 1
  | rejoin (pick : _) (left : _) (right : _) (returned : _) : Interactions (.rejoin pick left right returned) 1

theorem Step.counted (move : Step m w v) : ∃ n, Interactions move n := by
  cases move with
  | localStep p h t => exact ⟨0,.localStep p h t⟩
  | act p h r t => exact ⟨1,.act p h r t⟩
  | launch p h => exact ⟨1,.launch p h⟩
  | refuse p h => exact ⟨1,.refuse p h⟩
  | retire p h => exact ⟨1,.retire p h⟩
  | rejoin p l r t => exact ⟨1,.rejoin p l r t⟩

inductive History (m : Network C) : World C → Prop
  | entry : History m m.initial
  | step : History m u → Step m u v → History m v


private theorem collect_members (h : collect f ready = .ok xs) :
    (∀ c ∈ ready, ∃ ys, f c = .ok ys ∧ ∀ y ∈ ys, y ∈ xs) ∧
    (∀ x ∈ xs, ∃ c ∈ ready, ∃ ys, f c = .ok ys ∧ x ∈ ys) := by
  induction ready generalizing xs with
  | nil => cases h; simp
  | cons a as ih =>
    obtain ⟨bs,taken,rest⟩ := Result.bind_ok h
    obtain ⟨cs,more,eq⟩ := Result.bind_ok rest
    cases Except.ok.inj eq
    obtain ⟨included,found⟩ := ih more
    constructor
    · intro c mem
      rcases List.mem_cons.mp mem with rfl | old
      · exact ⟨bs,taken,fun _ h => List.mem_append_left _ h⟩
      · obtain ⟨ys,get,yes⟩ := included _ old
        exact ⟨ys,get,fun x h => List.mem_append_right _ (yes x h)⟩
    · intro x mem
      rcases List.mem_append.mp mem with head | tail
      · exact ⟨a,List.mem_cons_self,bs,taken,head⟩
      · obtain ⟨c,hc,ys,get,h⟩ := found _ tail
        exact ⟨c,List.mem_cons_of_mem _ hc,ys,get,h⟩

variable [DecidableEq C] [Hashable C]

private theorem collected (ok : successors m w = .ok xs) :
    collect (fun (a,c) => advance m w a c) w.actors = .ok xs := by
  unfold successors at ok
  dsimp only at ok
  split at ok
  · contradiction
  · exact ok

abbrev Visited (m : Network C) (w : World C) := Reach [m.initial] (successors m) w

/-- One edge of the compressed graph searched by the checker. -/
def Edge (m : Network C) (u v : World C) :=
  ∃ xs, successors m u = .ok xs ∧ v ∈ xs

/-- An interaction always crosses a compressed edge. Silent steps can
    stay within a local path or cross an edge when reaching a boundary. -/
inductive Projects (m : Network C) (u : World C) : Nat → World C → Prop
  | stay : Projects m u 0 u
  | boundary (edge : Edge m u v) : Projects m u 0 v
  | interaction (edge : Edge m u v) : Projects m u 1 v

theorem Projects.visited (h : Projects m u n v) (seen : Visited m u) : Visited m v := by
  cases h with
  | stay => exact seen
  | boundary edge | interaction edge =>
    obtain ⟨_,ran,mem⟩ := edge
    exact .step seen ran mem

private theorem closes (h : certify m = .ok ()) (reached : Visited m u) (mem : (a,c) ∈ u.actors) :
    ∃ ys, advance m u a c = .ok ys ∧ ∀ y ∈ ys, Edge m u y := by
  obtain ⟨xs,taken,_⟩ := progress h reached
  obtain ⟨ys,go,mem⟩ := (collect_members (collected taken)).1 _ mem
  exact ⟨ys,go, fun y hy => ⟨xs,taken,mem y hy⟩⟩

private theorem exposes (ok : frontier m start = .ok xs) (walk : Reach [start] (quiet m) b) :
    (∃ j js, m.head b = .silent (j::js)) ∨ Cursor.run b ∈ xs := by
  obtain ⟨reached,p,_⟩ := frontier_order ok
  obtain ⟨_,paths,closed⟩ := reachableFromRoots_exact p
  obtain ⟨ys,taken,_⟩ := closed b ((paths b).2 walk)
  cases h : m.head b with
  | silent xs =>
    cases xs with
    | nil => simp [quiet,h] at taken
    | cons a as => exact .inl ⟨_,_,rfl⟩
  | unknown why => simp [quiet,h] at taken
  | _ => exact .inr ((frontier_exact m ok).mpr ⟨b,walk,by simp [boundary,h]⟩)

private theorem Tracks.localStep (h : Tracks m u v) (admit_ : certify m = .ok ())
    (reached : Visited m u) (pick : v.actors.lookup who = some (.run pc))
    (head : m.head pc = .silent edges) (take : k ∈ edges) :
    ∃ after, Projects m u 0 after ∧ Tracks m after (Progress.update v who (.run k)) := by
  obtain ⟨c,_,mem,delay,keep⟩ := h.actors.at pick
  obtain ⟨from_,ps,rfl,start,walk⟩ :
      ∃ a ps, c = .run a ∧ m.head a = .silent ps ∧ Reach [a] (quiet m) pc := by
    cases delay with
    | same => exact ⟨_,_,rfl,head,.root List.mem_cons_self⟩
    | path first trace _ => exact ⟨_,_,rfl,first,trace⟩
  have path : Reach [from_] (quiet m) k := .step walk (by cases edges <;> simp_all [quiet]) take
  obtain ⟨ys,go,closed⟩ := closes admit_ reached mem
  simp only [advance,start] at go
  obtain ⟨xs,ok,eq⟩ := Result.bind_ok go
  rcases exposes ok path with ⟨j,js,current⟩ | arrived
  · refine ⟨u,.stay,h.same,?_⟩
    have lift := h.actors.set (.path start path current) who
    rw [keep] at lift
    exact lift
  · cases Except.ok.inj eq
    exact ⟨_,.boundary (closed _ (List.mem_map_of_mem arrived)), h.update who _⟩


omit [DecidableEq C] [Hashable C] in
private theorem Matched.ready (h : Matched m xs ys) (picked : ys.lookup who = some (.run pc))
    (visible : ∀ ts, m.head pc ≠ .silent ts) : (who,.run pc) ∈ xs := by
  obtain ⟨c,_,mem,delay,_⟩ := h.at picked
  cases delay with
  | same => exact mem
  | path _ _ now => exact (visible _ now).elim

theorem Tracks.project (h : Tracks m u v) (valid : certify m = .ok ())
    (start : Visited m u) {ran : Step m v w} (count : Interactions ran n) :
    ∃ after, Projects m u n after ∧ Tracks m after w := by
  cases count with
  | localStep picked head take => exact h.localStep valid start picked head take
  | act picked head replies take =>
    obtain ⟨ys,go,closed⟩ := closes valid start (h.actors.ready picked (by simp [head]))
    simp only [advance,head,h.same,replies,bind,Except.bind,pure,Except.pure] at go
    cases Except.ok.inj go
    exact ⟨_,.interaction (closed _ (List.mem_map_of_mem take)), ⟨rfl,h.actors.set .same _⟩⟩
  | launch picked head =>
    obtain ⟨ys,go,closed⟩ := closes valid start (h.actors.ready picked (by simp [head]))
    simp only [advance,head,pure,Except.pure] at go
    cases Except.ok.inj go
    exact ⟨_,.interaction (closed _ List.mem_cons_self),h.spawn _ _ _ _⟩
  | refuse picked head =>
    obtain ⟨ys,go,closed⟩ := closes valid start (h.actors.ready picked (by simp [head]))
    simp only [advance,head,pure,Except.pure] at go
    cases Except.ok.inj go
    exact ⟨_,.interaction (closed _ (List.mem_cons_of_mem _ List.mem_cons_self)),h.update _ _⟩
  | retire picked head =>
    obtain ⟨ys,go,closed⟩ := closes valid start (h.actors.ready picked (by simp [head]))
    simp only [advance,head,pure,Except.pure] at go
    cases Except.ok.inj go
    exact ⟨_,.interaction (closed _ List.mem_cons_self),h.update _ _⟩
  | rejoin picked left right returned =>
    obtain ⟨c,_,mem,delay,_⟩ := h.actors.at picked
    cases delay
    obtain ⟨ys,go,closed⟩ := closes valid start mem
    simp only [advance,h.actors.done left,h.actors.done right,returned,bind,Except.bind,pure,Except.pure] at go
    cases Except.ok.inj go
    exact ⟨_,.interaction (closed _ List.mem_cons_self),h.resume _ _⟩

theorem History.tracked (admit_ : certify m = .ok ()) (h : History m w) :
    ∃ u, Visited m u ∧ Tracks m u w := by
  induction h with
  | entry => exact ⟨_,.root List.mem_cons_self,.refl _⟩
  | step _ ran ih =>
    obtain ⟨u,start,same⟩ := ih
    obtain ⟨_,n⟩ := ran.counted
    obtain ⟨v,edge,tracks⟩ := same.project admit_ start n
    exact ⟨v,edge.visited start,tracks⟩


omit [DecidableEq C] [Hashable C] in
theorem History.named (h : History m w) : WellNamed w.actors := by
  induction h with
  | entry =>
    refine ⟨by simp [Network.initial,Unique],?_⟩
    intro a b c mem
    simp [Network.initial] at mem
  | step _ ran ih =>
    cases ran with
    | launch pick _ => exact ih.fork pick
    | rejoin _ left right _ => exact ih.rejoin left right
    | localStep pick _ _ | act pick _ _ _ | refuse pick _ | retire pick _ => exact ih.edit pick _

private theorem raw_enabled (picked : w.actors.lookup who = some c)
    (go : advance m w who c = .ok xs) (enabled : xs ≠ []) : ∃ v, Step m w v := by
  cases c with
  | done ok pc =>
    simp only [advance] at go
    split at go
    · contradiction
    · cases Except.ok.inj go; contradiction
  | join gate =>
    simp only [advance] at go
    split at go
    · split at go
      · obtain ⟨result,ok,_⟩ := Result.bind_ok go
        exact ⟨_,.rejoin picked (by assumption) (by assumption) ok⟩
      · cases Except.ok.inj go; contradiction
    · cases Except.ok.inj go; contradiction
  | run pc =>
    cases val : m.head pc with
    | act e y n =>
      simp only [advance,val] at go
      obtain ⟨out,ok,known⟩ := Result.bind_ok go
      cases out with
      | nil => cases Except.ok.inj known; contradiction
      | cons a all => cases a; exact ⟨_,.act picked val ok List.mem_cons_self⟩
    | fork => exact ⟨_,.launch picked val⟩
    | ret => exact ⟨_,.retire picked val⟩
    | unknown => simp [advance,val] at go
    | silent out =>
      cases out with
      | cons a all => exact ⟨_,.localStep picked val List.mem_cons_self⟩
      | nil =>
        simp only [advance,val] at go
        obtain ⟨_,walk,_⟩ := Result.bind_ok go
        obtain ⟨_,visit,_⟩ := frontier_order walk
        obtain ⟨_,exact_,closed⟩ := reachableFromRoots_exact visit
        obtain ⟨_,taken,_⟩ := closed pc ((exact_ _).mpr (.root List.mem_cons_self))
        simp [quiet,val] at taken

/-- Every *single-step* interleaving is complete or can take a real
    instruction. The checker explores only interaction boundaries. -/
theorem no_deadlock (accepted : certify m = .ok ()) (history : History m w) :
    complete w ∨ ∃ v, Step m w v := by
  obtain ⟨u,visit,tracks⟩ := history.tracked accepted
  rcases tracks.actors.equal_or_running with equal | ⟨who,b,_,_,mem,running⟩
  · have eq : u = w := by cases u; cases w; cases equal; cases tracks.same; rfl
    subst u
    obtain ⟨xs,replies,done | ready⟩ := progress accepted visit
    · exact .inl done
    · cases xs with
      | nil => contradiction
      | cons x tail =>
        obtain ⟨⟨a,c⟩,mem,ys,go,in_⟩ := (collect_members (collected replies)).2 _ List.mem_cons_self
        exact .inr (raw_enabled (history.named.unique.lookup mem) go (by intro e; cases e; contradiction))
  · exact .inr ⟨_,.localStep (history.named.unique.lookup mem) running List.mem_cons_self⟩

/-- The provider model has a defined reply set at every literal action.
    An empty set represents a blocked request. -/
theorem History.replies (accepted : certify m = .ok ()) (history : History m w)
    (picked : w.actors.lookup who = some (.run pc)) (head : m.head pc = .act e y n) :
    ∃ xs, event w.resources who e = .ok xs := by
  obtain ⟨u,seen,h⟩ := history.tracked accepted
  obtain ⟨_,go,_⟩ := closes accepted seen (h.actors.ready picked (by simp [head]))
  simp only [advance,head,h.same] at go
  obtain ⟨replies,ran,_⟩ := Result.bind_ok go
  exact ⟨replies,ran⟩

/-- Every running instruction in a *literal* history has been classified,
    including positions before the next interaction boundary. -/
theorem History.classified (accepted : certify m = .ok ()) (history : History m w)
    (picked : w.actors.lookup who = some (.run pc)) (reason) : m.head pc ≠ .unknown reason := by
  intro missing
  obtain ⟨front,seen,same⟩ := history.tracked accepted
  obtain ⟨_,go,_⟩ := closes accepted seen (same.actors.ready picked (by simp [missing]))
  simp [advance,missing] at go


omit [DecidableEq C] [Hashable C] in
private theorem matched_orders (h : Matched m xs ys) (r : Resources) :
    orderEdges m ⟨xs,r⟩ = orderEdges m ⟨ys,r⟩ := by
  by_cases empty : r.held.isEmpty
  · simp [orderEdges,empty]
  induction h with
  | nil => rfl
  | cons delay rest ih =>
    simp only [orderEdges,if_neg empty,List.flatMap_cons] at *
    rw [delay.same_event,ih]

/-- Silent scheduling cannot change the dependencies of actors waiting
    for a lock. One rank works across the entire small-step execution. -/
theorem lock_order_steps (accepted : certify m = .ok ()) :
    ∃ rank : Identity → Nat, ∀ w, History m w →
      ∀ edge ∈ orderEdges m w, rank edge.1 < rank edge.2 := by
  obtain ⟨rank,ordered⟩ := lock_order accepted
  refine ⟨rank,?_⟩
  intro w history e mem
  obtain ⟨u,visited,h⟩ := history.tracked accepted
  have eq : orderEdges m u = orderEdges m w := by
    cases u; cases w; cases h.same
    exact matched_orders h.actors _
  exact ordered u visited e (eq.symm ▸ mem)

end Vive.Core.Effects.Progress
