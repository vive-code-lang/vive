-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.ControlFlow.Levels.Complete
import Vive.Core.Check.NominalGrowth
import ViveProofs.Cost.Worklist

/-! Charge each indexed root check, declaration read, prerequisite lookup
    and level publication in the production solver. Suspended cursors
    have already requested their first prerequisite. -/
namespace ViveProofs.Cost.Levels

open Vive.ControlFlow.Levels
open Worklist (total)

variable {α : Type} {deps : Nat → List α} {find : α → Option Nat}

structure Work where
  checks : Nat := 0
  reads : Nat := 0
  lookups : Nat := 0
  published : Nat := 0
  peak : Nat := 0

def Work.plus (w z : Work) : Work :=
  ⟨w.checks+z.checks,w.reads+z.reads,w.lookups+z.lookups,w.published+z.published,max w.peak z.peak⟩

def fresh (s : Table) (i : Nat) (h : s[i]? = some 0) := s.set i 1 (Array.getElem?_eq_some_iff.mp h).1

inductive Walk (deps : Nat → List α) (find : α → Option Nat) : List (Cursor α) → Table → Option Table → Work → Prop
  | stop : Walk deps find [] s (some s) {}
  | publish (end_ : c.pending = [])
      (next : Walk deps find (resume cs c.height) (s.setIfInBounds c.pc (c.height+2)) out w) :
      Walk deps find (c::cs) s out (w.plus {published := 1, peak := cs.length+1})
  | refuse (head : c.pending = n::rest) (fail : find n = none ∨ ∃ j, find n = some j ∧ (s[j]? = none ∨ s[j]? = some 1)) :
      Walk deps find (c::cs) s none {lookups := 1, peak := cs.length+1}
  | open_ (head : c.pending = n::rest) (target : find n = some j) (unseen : s[j]? = some 0)
      (next : Walk deps find (⟨j,deps j,0⟩::c::cs) (fresh s j unseen) out w) :
      Walk deps find (c::cs) s out (w.plus {reads := 1,lookups := 1,peak := cs.length+1})
  | memo (head : c.pending = n::rest) (target : find n = some j) (known : Mark s j k)
      (next : Walk deps find (c.advance k :: cs) s out w) :
      Walk deps find (c::cs) s out (w.plus {lookups := 1,peak := cs.length+1})

theorem Walk.measured (cs : List (Cursor α)) (s) : ∃ w, Walk deps find cs s (walk deps find cs s) w := by
  fun_induction walk deps find cs s
  case case1 => rw [walk]; exact ⟨_,.stop⟩
  case case2 end_ ih => rw [publish_eq end_]; obtain ⟨_,h⟩ := ih; exact ⟨_,.publish end_ h⟩
  case case3 head miss => rw [absent head miss]; exact ⟨_,.refuse head (.inl miss)⟩
  case case4 head j target miss =>
    rw [stalled head target (.inl miss)]
    exact ⟨_,.refuse head (.inr ⟨j,target,.inl miss⟩)⟩
  case case5 head j target active =>
    rw [stalled head target (.inr active)]
    exact ⟨_,.refuse head (.inr ⟨j,target,.inr active⟩)⟩
  case case6 head j target unseen ih =>
    rw [descend head target unseen]
    obtain ⟨_,h⟩ := ih
    exact ⟨_,.open_ head target unseen h⟩
  case case7 head j target k known ih =>
    rw [reuse head target known]
    obtain ⟨_,h⟩ := ih
    exact ⟨_,.memo head target known h⟩

theorem Walk.run (h : Walk deps find cs s out w) : walk deps find cs s = out := by
  induction h with
  | stop => rw [walk]
  | publish end_ _ ih => exact (publish_eq end_).trans ih
  | refuse head fail =>
    rcases fail with missed | ⟨_,target,fail⟩
    · exact absent head missed
    · exact stalled head target fail
  | open_ head target unseen _ ih => exact (descend head target unseen).trans ih
  | memo head target known _ ih => exact (reuse head target known).trans ih

inductive Visit (deps : Nat → List α) (find : α → Option Nat) : Nat → Table → Option Table → Work → Prop
  | failed (bad : s[i]? = none ∨ s[i]? = some 1) : Visit deps find i s none {checks := 1}
  | memo (known : Mark s i k) : Visit deps find i s (some s) {checks := 1}
  | start (unused : s[i]? = some 0) (next : Walk deps find [⟨i,deps i,0⟩] (fresh s i unused) out w) :
      Visit deps find i s out (w.plus {checks := 1,reads := 1})

theorem Visit.measured (s) (i) : ∃ w, Visit deps find i s (visit deps find i s) w := by
  unfold visit
  split
  · rename_i h; exact ⟨_,.failed (.inl h)⟩
  · rename_i h; exact ⟨_,.failed (.inr h)⟩
  · rename_i h
    obtain ⟨_,x⟩ := Walk.measured (deps := deps) (find := find) [⟨i,deps i,0⟩] (fresh s i h)
    exact ⟨_,.start h x⟩
  · rename_i h; exact ⟨_,.memo h⟩

theorem Visit.run (h : Visit deps find i s out w) : visit deps find i s = out := by
  unfold visit
  cases h with
  | failed bad => split <;> simp_all
  | memo known => unfold Mark at known; split <;> simp_all
  | start unused next =>
    have := next.run
    split <;> simp_all [fresh]

inductive Schedule (deps : Nat → List α) (find : α → Option Nat) : Table → Nat → Nat → Option Table → Work → Prop
  | done : Schedule deps find s i 0 (some s) {}
  | error (first : Visit deps find i s none w) : Schedule deps find s i (n+1) none w
  | more (first : Visit deps find i s (some t) w) (next : Schedule deps find t (i+1) n out u) :
      Schedule deps find s i (n+1) out (w.plus u)

theorem Schedule.measured (s i n) : ∃ w, Schedule deps find s i n (scan deps find s i n) w := by
  induction n generalizing s i with
  | zero => exact ⟨_,.done⟩
  | succ n ih =>
    obtain ⟨_,one⟩ := Visit.measured (deps := deps) (find := find) s i
    rw [scan]
    cases eq : visit deps find i s <;> rw [eq] at one
    · exact ⟨_,.error one⟩
    · obtain ⟨_,h⟩ := ih _ _
      exact ⟨_,.more one h⟩

theorem Schedule.run (h : Schedule deps find s i n out w) : scan deps find s i n = out := by
  induction h with
  | done => rfl
  | error one => rw [scan,one.run]; rfl
  | more one _ ih => rw [scan,one.run]; exact ih

def free (s : Table) (f : Nat → Nat) := total s.size (fun i => if s[i]? = some 0 then f i else 0)
def unused (s : Table) := free s (fun _ => 1)
def unasked (deps : Nat → List α) (s : Table) := free s fun i => (deps i).length

private theorem debit (f : Nat → Nat) (s : Table) (m : s[i]? = some 0) :
    free (fresh s i m) f + f i = free s f := by
  unfold free fresh
  have hi := (Array.getElem?_eq_some_iff.mp m).1
  rw [Array.size_set]
  let a := fun j => if (s.set i 1 hi)[j]? = some 0 then f j else 0
  let b := fun j => if s[j]? = some 0 then f j else 0
  have e := Worklist.total_cell (f := a) (g := b) hi (by intro j _ ne; simp [a,b,Ne.symm ne])
  have az : a i = 0 := by simp [a]
  have bi : b i = f i := by simp [b,m]
  simpa only [az,bi,Nat.add_zero] using e

private theorem paid (f : Nat → Nat) (s : Table) (m : s[i]? = some 1) (h) :
    free (s.setIfInBounds i (h+2)) f = free s f := by
  unfold free
  rw [Array.size_setIfInBounds]
  apply Worklist.total_congr
  intro j hj
  by_cases same : i=j
  · subst j; simp [m,hj]
  · simp [same]

def suspended : List (Cursor α) → Nat
  | [] => 0
  | c::cs => c.pending.tail.length + suspended cs

def needed : List (Cursor α) → Nat
  | [] => 0
  | c::cs => c.pending.length + suspended cs

private theorem resumed (cs : List (Cursor α)) (h) :
    needed (resume cs h) = suspended cs ∧ (resume cs h).length = cs.length := by cases cs <;> exact ⟨rfl,rfl⟩

def Pays (out : Option Table) (used available : Nat) : Prop :=
  match out with | none => used ≤ available | some _ => used = available

def left (out : Option Table) (f : Table → Nat) := (out.map f).getD 0

def Account (deps : Nat → List α) (s : Table) (cs : List (Cursor α)) (checks : Nat) (out : Option Table) (w : Work) :=
  Pays out w.checks checks ∧
  Pays out (w.reads + left out unused) (unused s) ∧
  Pays out (w.published + left out unused) (unused s + cs.length) ∧
  Pays out (w.lookups + left out (unasked deps)) (unasked deps s + needed cs) ∧
  w.peak ≤ unused s + cs.length

theorem Walk.account (trace : Walk deps find cs s out w) (well : Sound deps find s) (live : Active deps find s cs) :
    Account deps s cs 0 out w := by
  induction trace with
  | stop => simp [Account,Pays,left,needed]
  | @publish xs out w c s empty _ ih =>
    obtain ⟨_,sound,_,ok⟩ := close live well empty
    have tail := ih sound ok
    have mark := live.marked List.mem_cons_self
    have u := paid (fun _ => 1) s mark c.height
    have a := paid (fun i => (deps i).length) s mark c.height
    obtain ⟨r,l⟩ := resumed xs c.height
    unfold Account at tail ⊢
    rw [l,r] at tail
    cases out <;> simp only [unused,unasked,Pays,needed,empty,List.length_nil,List.length_cons,Work.plus] at tail ⊢ <;> omega
  | refuse head _ => simp [Account,Pays,left,needed,head]; omega
  | @open_ n ns j s c cs out w head target m _ ih =>
    obtain ⟨_,sound,ok⟩ := Vive.ControlFlow.Levels.open_ live well m (waiting head target)
    have tail := ih sound ok
    have u := debit (fun _ => 1) s m
    have a := debit (fun i => (deps i).length) s m
    cases out <;> simp only [Account,unused,unasked,Pays,needed,head,suspended,List.length_cons,List.tail_cons,Work.plus] at tail ⊢ <;> omega
  | @memo n ns j s k cs out w c head target mark _ ih =>
    have tail := ih well (live.resume (waiting head target) mark)
    cases out <;> simp only [Account,Pays,needed,Cursor.advance,head,List.length_cons,List.tail_cons,Work.plus] at tail ⊢ <;> omega

theorem Visit.account (trace : Visit deps find i s out w) (well : Sound deps find s) :
    Account deps s [] 1 out w := by
  cases trace with
  | failed => simp [Account,Pays,left,needed]
  | memo => simp [Account,Pays,left,needed]
  | start m run =>
    obtain ⟨_,sound,todo⟩ := Vive.ControlFlow.Levels.open_ (cs := []) .nil well m (by simp [Waiting])
    have tail := run.account sound todo
    have u := debit (fun _ => 1) s m
    have a := debit (fun i => (deps i).length) s m
    cases out <;> simp only [Account,unused,unasked,Pays,needed,suspended,List.length_cons,List.length_nil,Work.plus] at tail ⊢ <;> omega

theorem Schedule.account (trace : Schedule deps find s i n out w) (well : Sound deps find s) :
    Account deps s [] n out w := by
  induction trace with
  | done => simp [Account,Pays,left,needed]
  | error hit => have first := hit.account well; simp only [Account,Pays] at first ⊢; omega
  | more hit run ih =>
    have first := hit.account well
    have next := ih (from_visit hit.run well).1.sound
    simp only [Account,Pays,left,Option.map_some,Option.getD_some,List.length_nil,needed] at first
    dsimp only [Option.map,Option.getD] at first
    rename_i out _
    cases out <;> simp only [Account,Pays,List.length_nil,needed,Work.plus] at next ⊢ <;> omega

private theorem untouched (n : Nat) (f : Nat → Nat) : free (Array.replicate n 0) f = total n f := by
  unfold free
  rw [Array.size_replicate]
  exact Worklist.total_congr (fun _ hi => by simp [hi])

private theorem exhausted (ran : scan deps find (Array.replicate n 0) 0 n = some t) (f : Nat → Nat) : free t f = 0 := by
  obtain ⟨⟨size,_,_⟩,done⟩ := from_scan ran (initial deps find n)
  simp only [Array.size_replicate] at size
  have nil : free t f = total t.size (fun _ => 0) := by
    apply Worklist.total_congr
    intro i hi
    obtain ⟨k,h⟩ := done i (by omega) (by omega)
    unfold Mark at h
    simp [h]
  simpa using nil

def Budget (n edges : Nat) (out : Option Table) (w : Work) :=
  Pays out w.checks n ∧ Pays out w.reads n ∧ Pays out w.lookups edges ∧ Pays out w.published n ∧ w.peak ≤ n

def Measured (deps : Nat → List α) (find : α → Option Nat) (n : Nat) (w : Work) :=
  let start := Array.replicate n 0
  Schedule deps find start 0 n (scan deps find start 0 n) w

def edges (deps : Nat → List α) (n : Nat) := total n (fun i => (deps i).length)

theorem accounting (measured : Measured deps find n w) : Budget n (edges deps n) (solve deps find n) w := by
  have counts := Schedule.account measured (initial deps find n)
  cases ran : scan deps find (Array.replicate n 0) 0 n with
  | none =>
    simp [Budget,solve,ran,Pays,edges,Account,unused,unasked,untouched,left,needed] at counts ⊢
    omega
  | some t =>
    simp [Budget,solve,ran,Pays,edges,Account,unused,unasked,untouched,left,needed,exhausted ran] at counts ⊢
    omega

/-- On success, every declaration is checked, read and published exactly
    once, and each prerequisite occurrence requires exactly one lookup.
    Rejection charges at most the same totals. The explicit stack contains
    at most one cursor per declaration. -/
theorem reader (deps : Nat → List α) (find : α → Option Nat) (n) :
    ∃ w, Measured deps find n w ∧ Budget n (edges deps n) (solve deps find n) w := by
  obtain ⟨w,h⟩ := Schedule.measured (deps := deps) (find := find) (Array.replicate n 0) 0 n
  exact ⟨w,h,accounting h⟩

private def Fits (r : Nat → Nat) (d : Nat) : List (Cursor α) → Prop
  | [] => True
  | c::cs => r c.pc + cs.length < d ∧ Fits r d cs

private theorem fits_resume (ok : Fits r d (cs : List (Cursor α))) : Fits r d (resume cs h) := by
  cases cs <;> exact ok

private theorem walk_depth (trace : Walk deps find cs s out w) (ok : Fits r d cs)
    (ranked : Ranks deps find s.size r) (well : Sound deps find s) (live : Active deps find s cs) : w.peak ≤ d := by
  induction trace with
  | stop => exact Nat.zero_le _
  | publish empty _ ih =>
    obtain ⟨_,sound,_,valid⟩ := close live well empty
    have t := ih (fits_resume ok.2) (by simpa using ranked) sound valid
    have one := ok.1
    simp only [Work.plus]; omega
  | refuse _ _ => have one := ok.1; dsimp; omega
  | @open_ n ns j s c cs out w head target m _ ih =>
    obtain ⟨_,sound,valid⟩ := Vive.ControlFlow.Levels.open_ live well m (waiting head target)
    have lower : r j < r c.pc := live.strict ranked (waiting head target) List.mem_cons_self
    have one := ok.1
    have le : r j + (c::cs).length < d := by simp only [List.length_cons]; omega
    have t := ih ⟨le,ok⟩ (by simpa [fresh] using ranked) sound valid
    simp only [Work.plus]; omega
  | memo head target mark _ ih =>
    have t := ih ok ranked well (live.resume (waiting head target) mark)
    have one := ok.1
    simp only [Work.plus]; omega

private theorem visit_depth (trace : Visit deps find i s out w) (ranked : Ranks deps find s.size r)
    (all : ∀ i < s.size, r i < d) (well : Sound deps find s) : w.peak ≤ d := by
  cases trace with
  | failed | memo => exact Nat.zero_le _
  | start m trace =>
    have ok := all i (Array.getElem?_eq_some_iff.mp m).1
    obtain ⟨_,sound,todo⟩ := Vive.ControlFlow.Levels.open_ (cs := []) .nil well m (by simp [Waiting])
    have := walk_depth (r := r) (d := d) trace ⟨ok,True.intro⟩ (by simpa [fresh] using ranked) sound todo
    simpa [Work.plus]

private theorem schedule_depth (trace : Schedule deps find s i n out w) (ranked : Ranks deps find s.size r)
    (all : ∀ i < s.size, r i < d) (well : Sound deps find s) : w.peak ≤ d := by
  induction trace with
  | done => exact Nat.zero_le _
  | error hit => exact visit_depth hit ranked all well
  | more hit _ ih =>
    have h := visit_depth hit ranked all well
    obtain ⟨⟨eq,next,_⟩,_⟩ := from_visit hit.run well
    have t := ih (eq.symm ▸ ranked) (eq.symm ▸ all) next
    simp only [Work.plus]; omega

/-- When the declaration levels are bounded by d−1, at most d cursors
    are simultaneously active, even with shared prerequisites. -/
theorem depth (m : Measured deps find n w) (ran : solve deps find n = some s)
    (bound : ∀ i < n, height s i < d) : w.peak ≤ d :=
  schedule_depth (r := height s) m (by simpa using ranks ran) (by simpa using bound) (initial deps find n)

open Vive.Core

def needs (rs : List Record) (i : Nat) := rs.toArray[i]!.fields.flatMap fun f => Check.recordDeps f.ty
def byName (rs : List Record) (n : String) := (Std.HashMap.ofList ((rs.map Record.name).zipIdx))[n]?

theorem records (rs : List Record) :
    ∃ w, Measured (needs rs) (byName rs) rs.length w ∧
      Budget rs.length (edges (needs rs) rs.length) (Check.dependencyLevels rs) w := by
  have eq : Check.dependencyLevels rs = solve (needs rs) (byName rs) rs.length := by
    simp only [Check.dependencyLevels,List.size_toArray,Check.NominalGrowth.prerequisites_eq]; rfl
  rw [eq]
  exact reader _ _ _

end ViveProofs.Cost.Levels
