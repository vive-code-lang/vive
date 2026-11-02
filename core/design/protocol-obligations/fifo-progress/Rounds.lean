-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Group

namespace FifoGroup
open Vive Language Standard

private abbrev rt := Standard.runtime 1 ticket

/-- A round offers each initial worker path a reliable turn with a common
    branch and allocation choice. It can include other real turns in any order. -/
structure Round (s : State) where
  turns : List (Turn Event)
  covers : ∃ branch alloc, ∀ path ∈ paths s, sample path branch alloc true ∈ turns

abbrev Policy := (c : Config) → Round c.1

def sweep (branch alloc : Bool) : Policy := fun c =>
  ⟨(paths c.1).map (fun path => sample path branch alloc true),
   ⟨branch,alloc,fun path mem => List.mem_map.mpr ⟨path,mem,rfl⟩⟩⟩

/-- Keep the actual turns supplied to the interpreter, including any polls
    that become redundant when an earlier turn changes the group's shape. -/
def drive (p : Image Op Cut) (c : Config) : List Policy → Option (Config × List (Turn Event))
  | [] => some (c,[])
  | choose :: rest => if c.1.result?.isSome then some (c,[]) else do
    let turns := (choose c).turns
    let d ← run rt p c.1 c.2 turns
    let (z,tail) ← drive p d rest
    return (z,turns ++ tail)

private theorem run_append {p : Image Op Cut} {c d z : Config} {xs ys : List (Turn Event)}
    (first : run rt p c.1 c.2 xs = some d) (last : run rt p d.1 d.2 ys = some z) :
    run rt p c.1 c.2 (xs ++ ys) = some z := by
  induction xs generalizing c with
  | nil => simp [run] at first; subst d; exact last
  | cons t rest ih =>
    change (tick p c t >>= fun q => run rt p q.1 q.2 rest) = some d at first
    change (tick p c t >>= fun q => run rt p q.1 q.2 (rest ++ ys)) = some z
    cases step : tick p c t with
    | none => simp [step] at first
    | some q => simpa [step] using ih (by simpa [step] using first : run rt p q.1 q.2 rest = some d)

theorem drive_agrees {p : Image Op Cut} {c z : Config} {policies : List Policy} {ts : List (Turn Event)}
    (h : drive p c policies = some (z,ts)) : run rt p c.1 c.2 ts = some z := by
  induction policies generalizing c ts with
  | nil => simp [drive] at h; obtain ⟨rfl,rfl⟩ := h; rfl
  | cons choose rest ih =>
    cases done_ : c.1.result?.isSome with
    | true => simp [drive,done_] at h; obtain ⟨rfl,rfl⟩ := h; rfl
    | false =>
      cases one : run rt p c.1 c.2 (choose c).turns with
      | none => simp [drive,done_,one] at h
      | some d =>
        cases more : drive p d rest with
        | none => simp [drive,done_,one,more] at h
        | some result =>
          obtain ⟨v,tail⟩ := result
          simp [drive,done_,one,more] at h
          obtain ⟨rfl,rfl⟩ := h
          exact run_append one (ih more)

private theorem idle_history {p : Image Op Cut} {c z : Config} {ts : List (Turn Event)}
    (h : countRun p c ts = some (z,0)) : ∀ t ∈ ts, tick p c t = some c := by
  induction ts generalizing c with
  | nil => simp
  | cons u us ih =>
    cases one : tick p c u with
    | none => simp [countRun,one] at h
    | some d =>
      cases more : countRun p d us with
      | none => simp [countRun,one,more] at h
      | some result =>
        obtain ⟨v,k⟩ := result
        by_cases eq : c = d
        · subst d
          simp [countRun,one,more] at h
          obtain ⟨rfl,rfl⟩ := h
          intro t mem
          rcases List.mem_cons.mp mem with rfl | tail
          · exact one
          · exact ih more t tail
        · simp [countRun,one,more,eq] at h

private theorem round_changes {p : Image Op Cut} {c z : Config} {n k : Nat}
    (cert : live p n c = true) (pending : c.1.result? = none) (round : Round c.1)
    (ran : countRun p c round.turns = some (z,k)) : 0 < k := by
  cases k with
  | zero =>
    obtain ⟨b,a,offered⟩ := round.covers
    obtain ⟨path,mem,d,step,change⟩ := ready_path cert pending b a
    exact False.elim (change (Option.some.inj (step.symm.trans (idle_history ran _ (offered path mem)))))
  | succ k => omega

private theorem counted {p : Image Op Cut} {c d : Config} {ts : List (Turn Event)}
    (ran : run rt p c.1 c.2 ts = some d) : ∃ k, countRun p c ts = some (d,k) := by
  have h := countRun_agrees p c ts
  cases count : countRun p c ts with
  | none => simp [count,ran] at h
  | some result =>
    obtain ⟨z,k⟩ := result
    simp [count,ran] at h
    subst z
    exact ⟨k,rfl⟩

private theorem enough_rounds {p : Image Op Cut} {c : Config} {n : Nat}
    (sup : supported p = true) (cert : live p n c = true) (ps : List Policy)
    (enough : n ≤ ps.length) :
    ∃ z ts, drive p c ps = some (z,ts) ∧ z.1.result?.isSome = true := by
  induction ps generalizing c n with
  | nil =>
    have zero : n = 0 := by simpa using enough
    subst n
    exact ⟨c,[],rfl,cert⟩
  | cons choose rest ih =>
    cases done_ : c.1.result? with
    | some v =>
      exact ⟨c,[],by simp [drive,done_],by simp [done_]⟩
    | none =>
      obtain ⟨d,_,one,_,_⟩ := reachable_cert sup cert (choose c).turns
      obtain ⟨k,count⟩ := counted one
      have spent := round_changes cert done_ (choose c) count
      obtain ⟨left,still,bound⟩ := residual_budget sup cert count
      have remain : left ≤ rest.length := by simp only [List.length_cons] at enough; omega
      obtain ⟨z,tail,ran,finished⟩ := ih still remain
      exact ⟨z,(choose c).turns ++ tail,by simp [drive,done_,one,ran],finished⟩

/-- After N scheduling rounds the group has actually returned. No bound on
    the number of turns inside one round or on host wall time is assumed. -/
theorem checked_rounds {p : Vive.Model.Scheduler.Checked} {e : Vive.Model.Scheduler.Executable p} {n : Nat}
    (admit : check p e n = .admitted) (id : Nat) (ps : List Policy) (enough : n ≤ ps.length) :
    ∃ z ts, drive p.image (initial e id) ps = some (z,ts) ∧
      run rt p.image (initial e id).1 (initial e id).2 ts = some z ∧ z.1.result?.isSome = true := by
  obtain ⟨sup,cert⟩ := admitted_facts admit id
  obtain ⟨z,ts,ran,done_⟩ := enough_rounds sup cert ps enough
  exact ⟨z,ts,ran,drive_agrees ran,done_⟩

end FifoGroup

#print axioms FifoGroup.drive_agrees
#print axioms FifoGroup.checked_rounds
