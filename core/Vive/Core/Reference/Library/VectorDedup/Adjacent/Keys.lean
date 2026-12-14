-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VectorDedup.Adjacent.Policy

namespace Vive.Core.Reference.Library.VectorDedup.Adjacent
open Machine

/-- An infallible call can have a single successor in the installed graph. -/
private def edge (fallible : Bool) (yes no : Nat) := if fallible then no else yes

private def routed (q : CheckedProc) (pc : Nat) : Bool :=
  match q.code[pc]? with
  | some (.step _ yes no) => yes != no
  | _ => false

private theorem resumeEdge (allow : ok = false → fallible = true)
    (tail_ : Returns p policy fuel ⟨q,if ok then yes else no,s⟩ m tag result_ after) :
    Returns p policy fuel ⟨q,if ok then yes else edge fallible yes no,s⟩ m tag result_ after := by
  cases ok
  · rw [allow rfl]
    exact tail_
  · exact tail_

def keyCode (project settle equal : String) (pa sa ea : Bool) : List Instr :=
  [.step (.call project [] [0,2,5] []) 1 (edge pa 1 3), .jump 4,
   .step (.call settle [] [1,5] []) 3 3, .ret false,
   .step (.call project [] [0,3,6] []) 5 (edge pa 5 2), .jump 8,
   .step (.call settle [] [1,6] []) 7 7, .jump 2,
   .step (.borrow 8 5 {}) 9 9, .step (.borrow 9 6 {}) 10 10,
   .step (.call equal [] [1,8,9,7] []) 15 (edge ea 15 16),
   .step (.call settle [] [1,6] []) 12 (edge sa 12 2),
   .step (.call settle [] [1,5] []) 13 (edge sa 13 3), .step (.set 4 (.reg 7)) 14 14, .ret true,
   .step (.endLoans [8,9]) 11 11, .step (.endLoans [8,9]) 6 6]

structure Projected (h : Handlers p) where
  project : Selected p
  settle : Selected p
  equal : Selected p
  projectsFallibly : Bool
  settlesFallibly : Bool
  comparesFallibly : Bool
  body : Body h.compare.proc (keyCode project.name settle.name equal.name
    projectsFallibly settlesFallibly comparesFallibly) 5

def projected? [DecidableEq Instr] (h : Handlers p) : Option (Projected h) := do
  let project ← Worker.find? p h.compare.proc 0 (fun _ => some ())
  let settle ← Worker.find? p h.compare.proc 2 (fun _ => some ())
  let equal ← Worker.find? p h.compare.proc 10 (fun _ => some ())
  let pa := routed h.compare.proc 0
  let sa := routed h.compare.proc 11
  let ea := routed h.compare.proc 10
  let body ← body? h.compare.proc (keyCode project.name settle.name equal.name pa sa ea) 5
  return ⟨project,settle,equal,pa,sa,ea,body.down⟩

structure Edit where
  policy : Value
  resident : Value
  memory : Memory

def Pair.edit (a : Pair) (later : Bool) (u : Edit) : Pair :=
  let state := {a.state with policy := u.policy, memory := u.memory}
  if later then {a with state,later := u.resident} else {a with state,earlier := u.resident}

def Pair.update (a : Pair) (s : Disposal) := {a with state := a.state.update s}

namespace Projected
variable {p : Checked} {h : Handlers p}

def produced (e : Projected h) (policy : RunPolicy) (a : Pair) (later : Bool)
    (u : Edit) (key : Option Value) (ticks : Nat) :=
  let resident := if later then a.later else a.earlier
  (key.isSome = false → e.projectsFallibly = true) ∧
  Returns p policy ticks (frame e.project.proc #[some a.state.policy,some resident,none])
    a.state.memory key.isSome #[some u.policy,some u.resident,key] u.memory

def settled (e : Projected h) (policy : RunPolicy) (a : Pair) (k : Value)
    (s : Disposal) (ok : Bool) (ticks : Nat) :=
  (ok = false → e.settlesFallibly = true) ∧
  Returns p policy ticks (frame e.settle.proc #[some a.state.settlement,some k])
    a.state.memory ok #[some s.settlement,none] s.memory

def compared (e : Projected h) (policy : RunPolicy) (a : Pair) (k₁ k₂ : Value)
    (s : Disposal) (word_ : Option UInt64) (ticks : Nat) :=
  (word_.isSome = false → e.comparesFallibly = true) ∧ ∃ (left right : Value),
    Returns p policy ticks (frame e.equal.proc #[some a.state.settlement,some (.reference k₁),
      some (.reference k₂),none]) a.state.memory word_.isSome
      #[some s.settlement,some left,some right,word_.map Value.word] s.memory

def slots (a : Pair) (k₁ k₂ : Option Value := none) (equal : Option UInt64 := none) : Slots :=
  #[some a.state.policy,some a.state.settlement,some a.later,some a.earlier,none,
    k₁,k₂,equal.map Value.word,none,none]

variable (e : Projected h)

theorem first (r : e.produced policy a true u key n)
    (tail_ : Returns p policy fuel ⟨h.compare.proc,if key.isSome then 4 else 3,slots (a.edit true u) key⟩
      u.memory answer.isSome (b.args answer) b.state.memory) :
    h.compared policy a b answer (n+fuel+2) := by
  have next_ : Returns p policy (fuel+1) ⟨h.compare.proc,if key.isSome then 1 else 3,slots (a.edit true u) key⟩
      u.memory answer.isSome (b.args answer) b.state.memory := by
    cases key
    · exact tail_.extend (by omega)
    · exact tail_.before (jump (e.body.site 1))
  unfold Handlers.compared
  rw [frame,entry_vacant_locals e.body.vacant]
  exact (e.project.call (s:=slots a) (e.body.site 0) rfl r.2 (Nat.le_refl 3) rfl (resumeEdge r.1 next_)).extend (by omega)

theorem second (r : e.produced policy a false u key n)
    (tail_ : Returns p policy fuel ⟨h.compare.proc,if key.isSome then 8 else 2,slots (a.edit false u) (some k) key⟩
      u.memory ok out mem) :
    Returns p policy (n+fuel+2) ⟨h.compare.proc,4,slots a (some k)⟩ a.state.memory ok out mem := by
  have next_ : Returns p policy (fuel+1) ⟨h.compare.proc,if key.isSome then 5 else 2,slots (a.edit false u) (some k) key⟩
      u.memory ok out mem := by
    cases key
    · exact tail_.extend (by omega)
    · exact tail_.before (jump (e.body.site 5))
  exact (e.project.call (s:=slots a (some k)) (e.body.site 4) rfl r.2 (Nat.le_refl 3) rfl (resumeEdge r.1 next_)).extend (by omega)

private def borrowed (a : Pair) (k₁ k₂ left right : Value) (flag : Option UInt64) : Slots :=
  #[some a.state.policy,some a.state.settlement,some a.later,some a.earlier,none,
    some k₁,some k₂,flag.map Value.word,some left,some right]

private theorem restored (a : Pair) (d : Disposal) (k₁ k₂ left right : Value)
    (flag : Option UInt64) :
    restoreArgs (borrowed a k₁ k₂ (.reference k₁) (.reference k₂) none) [1,8,9,7]
      #[some d.settlement,some left,some right,flag.map Value.word] =
        borrowed (a.update d) k₁ k₂ left right flag := rfl

theorem equalKeys (r : e.compared policy a k₁ k₂ d flag n)
    (tail_ : Returns p policy fuel ⟨h.compare.proc,if flag.isSome then 11 else 6,
        slots (a.update d) (some k₁) (some k₂) flag⟩ d.memory ok out mem) :
    Returns p policy (n+fuel+4) ⟨h.compare.proc,8,slots a (some k₁) (some k₂)⟩
      a.state.memory ok out mem := by
  obtain ⟨allow,left,right,run_⟩ := r
  let s := slots a (some k₁) (some k₂)
  let one := s.set! 8 (some (.reference k₁))
  let two := borrowed a k₁ k₂ (.reference k₁) (.reference k₂) none
  let ready := slots (a.update d) (some k₁) (some k₂) flag
  let back := borrowed (a.update d) k₁ k₂ left right flag
  have borrow₁ : runOp policy s a.state.memory (.borrow 8 5 {}) = .ok ⟨true,one,a.state.memory⟩ := rfl
  have borrow₂ : runOp policy one a.state.memory (.borrow 9 6 {}) = .ok ⟨true,two,a.state.memory⟩ := rfl
  have clear : runOp policy back d.memory (.endLoans [8,9]) = .ok ⟨true,ready,d.memory⟩ := rfl
  have next_ : Returns p policy (fuel+1) ⟨h.compare.proc,if flag.isSome then 15 else 16,back⟩
      d.memory ok out mem := by
    cases flag
    · exact tail_.before (step (yes:=6) (no:=6) (e.body.site 16) clear)
    · exact tail_.before (step (yes:=11) (no:=11) (e.body.site 15) clear)
  have called := e.equal.call (s:=two) (e.body.site 10) rfl run_ (Nat.le_refl 4) (restored ..) (resumeEdge allow next_)
  exact ((called.before (step (e.body.site 9) borrow₂)).before (step (e.body.site 8) borrow₁)).extend (by omega)

theorem abort (r : e.settled policy a k d ok n) (flag : Option UInt64) :
    Returns p policy (n+2) ⟨h.compare.proc,2,slots a (some k) none flag⟩ a.state.memory false
      (a.update d).args d.memory := by
  let t := slots (a.update d) none none flag
  have done_ : Returns p policy 1 ⟨h.compare.proc,if ok then 3 else 3,t⟩
      d.memory false (a.update d).args d.memory := by
    simp only [ite_self]
    exact ⟨t,ret (e.body.site 3),rfl⟩
  have delivered := e.settle.call (s:=slots a (some k) none flag) (e.body.site 2) rfl r.2 (Nat.le_refl 2) rfl done_
  exact delivered

private theorem finish (r : e.settled policy a k d ok n) (value : UInt64) :
    Returns p policy (n+3) ⟨h.compare.proc,12,slots a (some k) none (some value)⟩ a.state.memory ok
      ((a.update d).args (if ok then some value else none)) d.memory := by
  let t := slots (a.update d) none none (some value)
  have done_ : Returns p policy 2 ⟨h.compare.proc,if ok then 13 else 3,t⟩ d.memory ok
      ((a.update d).args (if ok then some value else none)) d.memory := by
    cases ok
    · exact ⟨t,ret (e.body.site 3),rfl⟩
    · let f := t.set! 4 (word value)
      have copy : runOp policy t d.memory (.set 4 (.reg 7)) = .ok ⟨true,f,d.memory⟩ := rfl
      exact ⟨f,(step (e.body.site 13) copy).trans (ret (e.body.site 14)),rfl⟩
  have delivered := e.settle.call (s:=slots a (some k) none (some value)) (e.body.site 12) rfl r.2 (Nat.le_refl 2) rfl (resumeEdge r.1 done_)
  exact delivered

def result (flag : Option UInt64) (b a : Bool) := if b && a then flag else none

/-- The second key is consumed first. Failure of either settlement
    suppresses the answer without skipping the other key. -/
theorem release (r₂ : e.settled policy a k₂ d₂ b n₂)
    (r₁ : e.settled policy (a.update d₂) k₁ d₁ c n₁) (flag : Option UInt64) :
    Returns p policy (n₂+n₁+4)
      ⟨h.compare.proc,if flag.isSome then 11 else 6,slots a (some k₁) (some k₂) flag⟩
      a.state.memory (result flag b c).isSome ((a.update d₁).args (result flag b c)) d₁.memory := by
  let t := slots a (some k₁) (some k₂) flag
  cases flag with
  | none =>
    have next_ := (e.abort r₁ none).before (jump (e.body.site 7))
    simp only [result,ite_self,Option.isSome_none]
    cases b <;>
      exact (e.settle.call (s:=t) (e.body.site 6) rfl r₂.2 (Nat.le_refl 2) rfl next_).extend (by omega)
  | some v =>
    cases b
    · exact (e.settle.call (s:=t) (e.body.site 11) rfl r₂.2 (Nat.le_refl 2) rfl
        (resumeEdge (yes:=12) (no:=2) r₂.1 (e.abort r₁ (some v)))).extend (by omega)
    · cases c <;>
        exact (e.settle.call (s:=t) (e.body.site 11) rfl r₂.2 (Nat.le_refl 2) rfl (e.finish r₁ v)).extend (by omega)

def edits (a : Pair) (later earlier : Edit) := (a.edit true later).edit false earlier

theorem rejectedLater (first_ : e.produced policy a true u none n) :
    h.compared policy a (a.edit true u) none (n+3) := by
  let b := a.edit true u
  have done_ : Returns p policy 1 ⟨h.compare.proc,3,slots b⟩ u.memory false b.args b.state.memory :=
    ⟨_,ret (e.body.site 3),rfl⟩
  exact e.first (answer:=none) first_ done_

theorem rejectedEarlier (first_ : e.produced policy a true u (some k) n)
    (second_ : e.produced policy (a.edit true u) false v none m)
    (dispose : e.settled policy (edits a u v) k d ok fuel) :
    h.compared policy a ((edits a u v).update d) none (n+m+fuel+6) := by
  have clean := e.abort dispose none
  have ready := e.second second_ clean
  have done_ := e.first (answer:=none) first_ ready
  exact Returns.extend done_ (by omega)

/-- The projection may edit each resident even on refusal. Equality
    borrows the keys. Publish an answer only after both keys settle. -/
theorem evaluated (first_ : e.produced policy a true u (some k₁) n₁)
    (second_ : e.produced policy (a.edit true u) false v (some k₂) n₂)
    (equal_ : e.compared policy (edits a u v) k₁ k₂ d flag m)
    (settle₂ : e.settled policy ((edits a u v).update d) k₂ d₂ b f₂)
    (settle₁ : e.settled policy ((edits a u v).update d₂) k₁ d₁ c f₁) :
    h.compared policy a ((edits a u v).update d₁) (result flag b c) (n₁+n₂+m+f₂+f₁+12) := by
  have clean := e.release settle₂ settle₁ flag
  have checked := e.equalKeys equal_ clean
  have ready := e.second second_ checked
  have done_ := e.first (answer:=result flag b c) first_ ready
  exact Returns.extend done_ (by omega)

end Projected
end Vive.Core.Reference.Library.VectorDedup.Adjacent
