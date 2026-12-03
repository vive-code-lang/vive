-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Scope.Usage.Branches
import ViveProofs.Scheduling.Scope.Usage.Choices

namespace ViveProofs.Scheduling.Scope.Usage
open Vive.Surface

open Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)

theorem Flow.follows (l : Follows false a s t) (r : Flow t u b flag) : Flow s u (followed a b) flag :=
  ⟨l.followed r.1,fun both => r.2 (continues_followed.mp both).2⟩

theorem Controls.then_ {m : Solve α} {f : α → Solve Bool}
    (l : Checks a m false) (r : ∀ x, Controls b (f x)) : Controls (followed a b) (m >>= f) := by
  intro _ _ _ ok
  obtain ⟨x,_,first,last⟩ := (reads_bind ..).mp ok
  exact Flow.follows (l.success first) (r x _ _ _ last)

theorem Controls.before {m : Solve α} {f : α → Solve Bool}
    (l : Still m false) (r : ∀ x, Controls b (f x)) : Controls b (m >>= f) := by
  simpa only [before_idle] using then_ l r

theorem Controls.checks (valid : Controls p act) : Checks p act false := ⟨fun ok => (valid _ _ _ ok).1⟩

theorem Checks.closed (h : Checks p act false) (done : ¬continues p) : Controls p act :=
  fun _ _ _ ok => ⟨h.success ok,fun go => (done go).elim⟩

@[simp] theorem stops : ¬ continues return_ := by rintro ⟨_,_,bad⟩; cases bad

theorem Checks.nested (rule : Checks p act false) : Checks p (Elaboration.nested act) false := by
  constructor
  intro s b t h
  simp [Elaboration.nested,and_assoc] at h
  obtain ⟨_,_,ok,rfl,rfl⟩ := h
  have good := rule.success ok
  exact ⟨⟨good.frame.depth,by simp⟩,good.history⟩

theorem choice_pair (a b : Paths) : choice [a,b] = either a b := by
  funext ns e
  apply propext
  simp [choice,either,or_and_right,exists_or]

def beginLoop (s : Problem) := {s with inside := s.inside+1}

def endLoop (s z : Problem) := {z with inside := z.inside-1,pending := s.pending}

/-- A guard and a body checked at the next loop depth cannot
    consume the enclosing scope's observations. A lexical return
    inside the loop is possible only after they have been settled. -/
theorem loop (first : Follows false test (beginLoop s) a) (second : Follows false body a b) :
    Flow s (endLoop s b) (Loop test body) false := by
  have same := first.frame.depth.trans second.frame.depth
  have x : b.inside = s.inside+1 := (congrArg Prod.fst same).symm
  have d : b.taskDepth = s.taskDepth := (congrArg Prod.snd same).symm
  refine ⟨⟨⟨by simp [depth,endLoop,x,d],by simp⟩,fun h => ?_⟩,fun _ => rfl⟩
  change s.taskDepth ≤ s.inside at h
  have start : entered (beginLoop s) := by change s.taskDepth ≤ s.inside+1; omega
  have no : accessible (beginLoop s) = False := by simp [accessible,depth,beginLoop]; omega
  have a := first.history start
  have b := second.history (first.frame.inside ▸ start)
  rw [no] at a
  rw [←first.frame.access,no] at b
  exact Balanced.repeat a b

/-- When a pattern fails its else block must transfer. The
    success arm retains the entering pending set. -/
theorem otherwise (rule : Flow s t body true) :
    Follows false (either idle body) s {t with pending := s.pending} := by
  refine ⟨⟨rule.1.frame.depth,by simp⟩,fun h => ?_⟩
  exact Balanced.idle.either ((rule.1.history h).finish (fun yes => by cases rule.2 yes))

theorem Controls.after {m : Solve Bool} {f : Bool → Solve Bool}
    (h : Controls b m) (inert : ∀ x, Still (f x) false) (kept : ∀ x, Yields (· = x) (f x)) :
    Controls b (m >>= f) := by
  intro _ _ _ ok
  obtain ⟨x,_,run,more⟩ := (reads_bind ..).mp ok
  obtain ⟨state,flag⟩ := h _ _ _ run
  exact ⟨by simpa using state.followed ((inert x).success more),fun h => ((kept x).success more).trans (flag h)⟩

theorem choices {α : Type} {arms : Array α} {paths : α → Paths} {action : α → Solve Bool}
    (forms : ∀ x ∈ arms, Controls (paths x) (action x)) :
    Controls (choice (arms.toList.map paths)) (Elaboration.branches site arms action) := by
  intro s t flag ok
  obtain ⟨calls,live⟩ := branches forms ok
  exact ⟨calls.forget,live⟩

end ViveProofs.Scheduling.Scope.Usage
