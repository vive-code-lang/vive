-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Elision.RowsProof
import Vive.Core.Optimize.CountedAccess

namespace Vive.Core.Loops
open Reference

private theorem Route.same (a : Route p stop pc xs) (b : Route p stop pc ys)
    (short : stop ∉ xs) (other : stop ∉ ys) : xs = ys := by
  induction a generalizing ys with
  | done => cases b <;> first | rfl | exact False.elim (other List.mem_cons_self)
  | jump src _ ih | step src _ ih =>
    cases b with
    | done => exact False.elim (short List.mem_cons_self)
    | jump here tail | step here tail =>
      cases Option.some.inj (src.symm.trans here)
      all_goals exact congrArg (List.cons _) (ih tail (fun h => short (List.mem_cons_of_mem _ h))
        (fun h => other (List.mem_cons_of_mem _ h)))

private theorem Route.slice (path : Route p stop pc xs) (hit : xs[i]? = some dst) :
    Route p stop dst (xs.drop i) := by
  induction path generalizing i with
  | done => simp at hit
  | jump from_ tail ih =>
    cases i with
    | zero => cases hit; exact .jump from_ tail
    | succ i => exact ih hit
  | step from_ tail ih =>
    cases i with
    | zero => cases hit; exact .step from_ tail
    | succ i => exact ih hit

private theorem Route.omits (h : Route.read p stop pc depth = some path) : stop ∉ path.val := by
  induction depth generalizing pc with
  | zero =>
    by_cases eq : pc = stop <;> simp [read,eq] at h
    cases h; simp
  | succ n ih =>
    by_cases eq : pc = stop
    · simp [read,eq] at h; cases h; simp
    · rw [read] at h
      simp only [eq,dite_false,pure_bind] at h
      split at h <;> try contradiction
      all_goals
        obtain ⟨tail,got,picked⟩ := Option.bind_eq_some.mp h
        cases picked
        simp [Ne.symm eq,ih got]

theorem Spine.distinct {i j pc : Nat} (picked : Spine.read? p r = some spine) (left : spine.body[i]? = some pc)
    (right : spine.body[j]? = some pc) : i = j := by
  have stops : spine.latch ∉ spine.pcs := by
    unfold Spine.read? at picked
    repeat' first | contradiction | split at picked
    obtain ⟨route,read,chosen⟩ := Option.bind_eq_some.mp picked
    cases chosen
    exact Route.omits read
  have limit : ∀ {n}, spine.body[n]? = some pc → n ≤ spine.pcs.length := by
    intro n atPC; have := (List.getElem?_eq_some_iff.mp atPC).1
    simp [Spine.body] at this; omega
  have a := limit left
  have b := limit right
  by_cases latch : pc = spine.latch
  · have last : ∀ (n : Nat), spine.body[n]? = some pc → n = spine.pcs.length := by
      intro n h; have := limit h
      by_cases earlier : n < spine.pcs.length
      · rw [Spine.body,List.getElem?_append_left earlier,latch] at h
        exact False.elim (stops (List.mem_iff_getElem?.mpr ⟨_,h⟩))
      · omega
    exact (last _ left).trans (last _ right).symm
  have earlier : ∀ (n : Nat), spine.body[n]? = some pc → spine.pcs[n]? = some pc := by
    intro n h
    by_cases less : n < spine.pcs.length
    · simpa [Spine.body,List.getElem?_append_left less] using h
    have := limit h
    have last : n = spine.pcs.length := by omega
    simp [Spine.body,last] at h
    exact False.elim (latch h.symm)
  have l := spine.route.slice (earlier _ left)
  have r := spine.route.slice (earlier _ right)
  have same := l.same r (fun h => stops (List.mem_of_mem_drop h)) (fun h => stops (List.mem_of_mem_drop h))
  have sizes := congrArg List.length same
  simp only [List.length_drop] at sizes
  omega


private theorem starts (route : Route p latch first pcs) :
    (pcs ++ [latch]).head?.getD head = first := by
  cases route <;> rfl

private theorem firstOf {body : List Nat} (hit : body[i]? = some pc) :
    (body.take i).head?.getD pc = body.head?.getD head := by
  cases body <;> cases i <;> simp_all

private theorem step_header (loop : CountedAccess.Loop p stored) (active : loop.active s) :
    RawStep p policy loop.head s loop.first s := by
  obtain ⟨x,y,l,r,pass⟩ := active
  have raw : runOp policy s {} (.cmp .lt (.reg loop.index) loop.limit) = .ok ⟨true,s,{}⟩ := by
    simp [runOp,IR.Cmp.eval,l,r,pass,bind,pure,Except.bind,Except.pure]
  exact .op loop.header raw

/-- Preserve both the whole-worker visit and the original within-loop
    path, using the actual operations at each position on the spine. -/
private def Here (loop : CountedAccess.Loop p stored) (policy : RunPolicy)
    (start init : Slots) (pc : Nat) (s : Slots) :=
  Analysis.Visit (RawStep p policy) start pc s ∧ ∀ r : IndexedRows.Plan, (r.scope loop.toSpine).Path p policy init pc s

private theorem Here.next {loop : CountedAccess.Loop p stored} (prev : Here loop policy start init pc s)
    (here : pc ∈ loop.head :: loop.body) (there : dst ∈ loop.head :: loop.body)
    (edge : RawStep p policy pc s dst t) : Here loop policy start init dst t := by
  refine ⟨prev.1.next edge,fun r => (prev.2 r).edge ?_ ?_ edge⟩
  all_goals
    change ((Std.HashSet.ofList loop.body).insert loop.head).contains _ = true
    simp [eq_comm (a := loop.head), ←List.mem_cons, here, there]

private theorem Here.walk {loop : CountedAccess.Loop p stored} (ran : Runs p policy stop pcs s t)
    (before : Here loop policy start init (pcs.head?.getD stop) s)
    (body : pcs ⊆ loop.body) (after : stop ∈ loop.head :: loop.body) :
    Here loop policy start init stop t := by
  induction ran with
  | done => exact before
  | @step pc s t pcs _ edge _ ih =>
    apply ih _ (fun _ h => body (List.mem_cons_of_mem _ h))
    apply before.next (List.mem_cons_of_mem _ (body List.mem_cons_self)) _ edge
    cases pcs with
    | nil => exact after
    | cons one _ => exact List.mem_cons_of_mem _ (body (List.mem_cons_of_mem _ List.mem_cons_self))

private theorem Here.body {loop : CountedAccess.Loop p stored}
    (before : Here loop policy start init loop.head s) (active : loop.active s) :
    Here loop policy start init loop.first s := by
  apply before.next List.mem_cons_self _ (step_header loop active)
  apply List.mem_cons_of_mem
  have from_ := starts (head := loop.head) loop.route
  change loop.first ∈ loop.pcs ++ [loop.latch]
  rw [← from_]
  cases loop.pcs <;> simp

theorem completed_spine {loop : CountedAccess.Loop p stored}
    (arrived : Analysis.Visit (RawStep p policy) start loop.head init)
    (laps : CountedAccess.Laps loop policy init j s) (active : loop.active s)
    (member : loop.body[k]? = some pc)
    (part : Runs p policy pc (loop.body.take k) s t) :
    Analysis.Visit (RawStep p policy) start pc t ∧
      ∀ r : IndexedRows.Plan, (r.scope loop.toSpine).Path p policy init pc t := by
  have prev : Here loop policy start init loop.head s := by
    clear active part
    induction laps with
    | start => exact ⟨arrived,fun _ => .enter⟩
    | next _ test turn ih =>
      refine Here.walk turn ?_ (fun _ h => h) List.mem_cons_self
      rw [Spine.body,starts loop.route]
      exact ih.body test
  apply Here.walk part _ (fun _ h => List.mem_of_mem_take h)
    (List.mem_cons_of_mem _ (List.mem_iff_getElem?.mpr ⟨_,member⟩))
  rw [firstOf (head := loop.head) member,Spine.body,starts loop.route]
  exact prev.body active


theorem Spine.fitted (ready : CountedAccess.Loop.ofSpine? spine stored region = some loop) :
    loop.toSpine = spine := by
  unfold CountedAccess.Loop.ofSpine? at ready
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some.mp ready
  obtain ⟨_,_,picked⟩ := Option.bind_eq_some.mp rest
  dsimp only at picked
  split at picked
  · obtain ⟨_,_,done⟩ := Option.bind_eq_some.mp picked
    cases done; rfl
  · simp only [pure_bind] at picked
    split at picked
    · obtain ⟨_,_,done⟩ := Option.bind_eq_some.mp picked
      cases done; rfl
    · split at picked <;> try contradiction
      obtain ⟨_,_,checked⟩ := Option.bind_eq_some.mp picked
      obtain ⟨_,_,done⟩ := Option.bind_eq_some.mp checked
      cases done; rfl

end Vive.Core.Loops
