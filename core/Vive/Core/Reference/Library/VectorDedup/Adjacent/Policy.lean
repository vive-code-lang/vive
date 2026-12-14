-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VectorDedup.Adjacent.Steps

namespace Vive.Core.Reference.Library.VectorDedup.Adjacent
open Machine

/-- Each next comparison takes at most nine local instructions in
    addition to the children's budgets. Early exits restore the suffix. -/
theorem Certificate.walk (e : Certificate p q) (l : Layout)
    (h : Walk e.h policy input a ok output b ticks) :
    ∀ (kept : Array Value) (gaps : Nat) (x : Value) (xs : List Value), input = x::xs →
      Returns p policy (ticks+9*xs.length+8) ⟨q,8,l.live a ⟨kept,gaps,x,xs⟩⟩ a.memory ok
        (frameSlots l.cap (kept.toList ++ output) b) b.memory := by
  induction h with
  | empty => intro _ _ _ _ eq;cases eq
  | last =>
    intro kept gaps x xs eq
    cases eq
    exact e.last l _ kept gaps _
  | @rejected a y x r n xs cmp =>
    intro kept gaps _ _ eq
    cases eq
    exact (e.compare l cmp (e.rejected l r kept gaps xs)).extend (by simp only [List.length_cons];omega)
  | @distinct a y x r n xs ok ys c k cmp next ih =>
    intro kept gaps _ _ eq
    cases eq
    have moved := e.advance l r (ih (kept.push r.earlier) gaps _ _ rfl)
    rw [show (kept.push r.earlier).toList ++ ys = kept.toList ++ r.earlier :: ys by simp [List.append_assoc]] at moved
    exact (e.compare l cmp moved).extend (by simp only [List.length_cons];omega)
  | @consumed a y x r w n d m xs ok ys c k cmp nz settled next ih =>
    intro kept gaps _ _ eq
    cases eq
    have again := e.continue_ l w (ih kept (gaps+1) _ _ rfl)
    have done_ := e.settle l r nz settled again
    exact (e.compare l cmp done_).extend (by simp only [List.length_cons];omega)
  | @interrupted a y x r w n d m xs cmp nz settled =>
    intro kept gaps _ _ eq
    cases eq
    have stop := e.interrupted (policy:=policy) l (r.state.update d) kept (gaps+1) r.earlier xs w
    have done_ := e.settle l r nz settled stop
    exact (e.compare l cmp done_).extend (by simp only [List.length_cons];omega)

private def Layout.start (l : Layout) (xs : List Value) (s : Context) (size : Option UInt64) : Slots :=
  #[some (.buffer l.cap xs.toArray),some s.policy,some s.settlement,none,none,none,none,size.map Value.word]

private theorem Certificate.open_ (e : Certificate p q) (l : Layout)
    (h : Walk e.h policy (x::xs) a ok output b ticks) :
    Returns p policy (ticks+9*xs.length+11) ⟨q,3,l.start (x::xs) a (some l.size)⟩ a.memory ok
      (frameSlots l.cap output b) b.memory := by
  let s := l.start (x::xs) a (some l.size)
  let c := Core.Compaction.start (x::xs).toArray
  let t := l.slots a c
  have init := compactOpen_at policy s a.memory 0 3 l.cap (x::xs).toArray (.lit 0) 0 rfl rfl
  simp only [UInt64.reduceToNat,Nat.zero_le,↓reduceIte,Core.Compaction.startAt_zero] at init
  have take : runOp policy t a.memory (.compactNext 3 5) = .ok ⟨true,l.live a ⟨#[],0,x,xs⟩,a.memory⟩ := rfl
  have loop_ := e.walk l h #[] 0 _ _ rfl
  exact ((loop_.before (jump (e.body.site 5))).before (step (e.body.site 4) take)).before (step (e.body.site 3) init)

private theorem Walk.short (h : Walk handlers policy xs a ok ys b ticks) (tiny : xs.length < 2) :
    ok = true ∧ ys = xs ∧ b = a := by
  cases h <;> first | exact ⟨rfl,rfl,rfl⟩ | (simp only [List.length_cons] at tiny; omega)

/-- Execute the admitted adjacent worker against exactly the reached
    comparison and settlement replies. The vector retains its capacity. -/
theorem Certificate.executes (e : Certificate p q) (cap : Nat)
    (h : Walk e.h policy xs a ok ys b ticks) (fit : xs.length < UInt64.size) :
    Returns p policy (ticks+9*xs.length+4) (frame q (frameSlots cap xs a)) a.memory ok
      (frameSlots cap ys b) b.memory := by
  let l := Layout.mk cap xs.length.toUInt64
  let s := l.start xs a none
  let t := l.start xs a (some l.size)
  have count : runOp policy s a.memory (.len 7 0) = .ok ⟨true,t,a.memory⟩ := rfl
  have test : runOp policy t a.memory (.cmp .lt (.reg 7) (.lit 2)) =
      .ok ⟨decide (xs.length < 2),t,a.memory⟩ := by
    rw [←cmp_lt fit (by decide : 2 < UInt64.size)]
    rfl
  have tail_ : Returns p policy (ticks+9*xs.length+2) ⟨q,if decide (xs.length < 2) then 2 else 3,t⟩
      a.memory ok (frameSlots cap ys b) b.memory := by
    by_cases small : xs.length < 2
    · rw [if_pos (decide_eq_true small)]
      obtain ⟨rfl,rfl,rfl⟩ := h.short small
      apply Returns.extend (n:=1) _ (by omega)
      exact ⟨t,ret (e.body.site 2),rfl⟩
    · rw [if_neg (by simpa using small)]
      cases xs with
      | nil => contradiction
      | cons x xs =>
        exact (e.open_ l h).extend (by simp only [List.length_cons];omega)
  rw [frame,entry_vacant_locals e.body.vacant]
  exact (tail_.before (step (e.body.site 1) test)).before (step (e.body.site 0) count)

def forwardCode (name : String) : List Instr :=
  [.step (.call name [] [0,1,2] []) 1 2,.ret true,.ret false]

/-- Both policy-taking exports forward the vector and the two state slots. -/
structure Public (p : Checked) (q : CheckedProc) where
  worker : Worker p (Certificate p)
  body : Body q (forwardCode worker.name) 0

def public? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Public p q) := do
  let worker ← Worker.find? p q 0 (read? p)
  let body ← body? q (forwardCode worker.name) 0
  return ⟨worker,body.down⟩

theorem Public.executes (e : Public p q) (cap : Nat)
    (h : Walk e.worker.cert.h policy xs a ok ys b ticks) (fit : xs.length < UInt64.size) :
    Returns p policy (ticks+9*xs.length+6) (frame q (frameSlots cap xs a)) a.memory ok
      (frameSlots cap ys b) b.memory := by
  let arg := frameSlots cap xs a
  let out := frameSlots cap ys b
  have done_ : Returns p policy 1 ⟨q,if ok then 1 else 2,out⟩ b.memory ok out b.memory := by
    cases ok <;> exact ⟨out,ret (e.body.site _),rfl⟩
  have body := e.worker.cert.executes cap h fit
  rw [frame,entry_vacant_locals e.body.vacant]
  exact e.worker.call (s:=arg) (e.body.site 0) rfl body (Nat.le_refl 3) rfl done_

/-- The default settlement consumes a value by ordinary Core release. -/
def Drops (q : CheckedProc) := Body q [.step (.drop 1) 1 1,.ret true] 0

def drops? [DecidableEq Instr] (q : CheckedProc) : Option (PLift (Drops q)) := body? q _ 0

theorem Drops.executes (drop_ : Drops q) (state item : Value) (m : Memory) :
    Returns p policy 2 (frame q #[some state,some item]) m true
      #[some state,none] (release item m) := by
  let s : Slots := #[some state,some item]
  let t : Slots := #[some state,none]
  have clean : runOp policy s m (.drop 1) = .ok ⟨true,t,release item m⟩ := rfl
  rw [frame,entry_vacant_locals drop_.vacant]
  exact ⟨t,(step (drop_.site 0) clean).trans (ret (drop_.site 1)),rfl⟩

theorem Handlers.disposable (h : Handlers p) (drop_ : Drops h.dispose.proc) (a : Pair) :
    h.disposed policy a true ⟨a.state.settlement,release a.later a.state.memory⟩ 2 :=
  drop_.executes a.state.settlement a.later a.state.memory

def implicitCode (name : String) : List Instr :=
  [.step (.pack 2 []) 1 1, .step (.call name [] [0,1,2] []) 2 4,
   .step (.drop 2) 3 3, .ret true, .step (.drop 2) 5 5, .ret false]

structure Implicit (p : Checked) (q : CheckedProc) where
  public_ : Worker p (Public p)
  drops : Drops public_.cert.worker.cert.h.dispose.proc
  body : Body q (implicitCode public_.name) 1

def implicit? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Implicit p q) := do
  let public_ ← Worker.find? p q 1 (public? p)
  let body ← body? q (implicitCode public_.name) 1
  let drop_ ← drops? public_.cert.worker.cert.h.dispose.proc
  return ⟨public_,drop_.down,body.down⟩

def implicitSlots (cap : Nat) (xs : List Value) (state : Value) : Slots :=
  #[some (.buffer cap xs.toArray),some state]

theorem Implicit.executes (e : Implicit p q) (cap : Nat) (fit : xs.length < UInt64.size)
    (h : Walk e.public_.cert.worker.cert.h policy xs ⟨state,.record [],m⟩ ok ys b ticks) :
    Returns p policy (ticks+9*xs.length+10) (frame q (implicitSlots cap xs state)) m ok
      (implicitSlots cap ys b.policy) (release b.settlement b.memory) := by
  let s := (implicitSlots cap xs state).push none
  let args := frameSlots cap xs ⟨state,.record [],m⟩
  let t := frameSlots cap ys b
  let out := (implicitSlots cap ys b.policy).push none
  let last_ := release b.settlement b.memory
  have pack_ : runOp policy s m (.pack 2 []) = .ok ⟨true,args,m⟩ := rfl
  have clean : runOp policy t b.memory (.drop 2) = .ok ⟨true,out,last_⟩ := rfl
  have done_ : Returns p policy 2 ⟨q,if ok then 2 else 4,t⟩ b.memory ok (implicitSlots cap ys b.policy) last_ := by
    cases ok
    · exact ⟨out,(step (e.body.site 4) clean).trans (ret (e.body.site 5)),rfl⟩
    · exact ⟨out,(step (e.body.site 2) clean).trans (ret (e.body.site 3)),rfl⟩
  have body := e.public_.cert.executes cap h fit
  have called := e.public_.call (s:=args) (e.body.site 1) rfl body (Nat.le_refl 3) rfl done_
  rw [frame,entry_vacant_locals e.body.vacant]
  exact called.before (step (e.body.site 0) pack_)

def mutableCode (name : String) : List Instr :=
  [.step (.call name [] [0,2,3,4] []) 1 2,.ret true,.ret false]

/-- The mutable predicate receives the later resident first. The decision
    worker retains the settlement state across either ordinary exit. -/
structure Mutable (h : Handlers p) where
  predicate : Selected p
  body : Body h.compare.proc (mutableCode predicate.name) 0

def mutable? [DecidableEq Instr] (h : Handlers p) : Option (Mutable h) := do
  let predicate ← Worker.find? p h.compare.proc 0 (fun _ => some ())
  let body ← body? h.compare.proc (mutableCode predicate.name) 0
  return ⟨predicate,body.down⟩

def Pair.mutableSlots (a : Pair) (value : Option UInt64 := none) : Slots :=
  #[some a.state.policy,some a.later,some a.earlier,value.map Value.word]

theorem Mutable.compared {h : Handlers p} (e : Mutable h) (a b : Pair) (answer : Option UInt64)
    (kept : b.state.settlement = a.state.settlement)
    (run_ : Returns p policy fuel (frame e.predicate.proc a.mutableSlots) a.state.memory answer.isSome
      (b.mutableSlots answer) b.state.memory) :
    h.compared policy a b answer (fuel+2) := by
  let out := b.args answer
  have done_ : Returns p policy 1 ⟨h.compare.proc,if answer.isSome then 1 else 2,out⟩
      b.state.memory answer.isSome out b.state.memory := by
    cases answer <;> exact ⟨out,ret (e.body.site _),rfl⟩
  have restore : restoreArgs a.args [0,2,3,4] (b.mutableSlots answer) = out := by
    unfold out Pair.args
    rw [kept]
    rfl
  unfold Handlers.compared
  rw [frame,entry_vacant_locals e.body.vacant]
  exact e.predicate.call (s:=a.args) (e.body.site 0) rfl run_ (Nat.le_refl 4) restore done_

end Vive.Core.Reference.Library.VectorDedup.Adjacent
