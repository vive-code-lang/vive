-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.ScalarArray.Bindings

/-! Pair an individual array edit with the instruction that replaces it.
    Each accepted edit specifies its successor and the new frame relation. -/

namespace Vive.Compiler.Optimization.ScalarArray
open Core Reference

structure Row where
  hidden : Hidden
  bindings : Bindings
  deriving DecidableEq, Inhabited

def Row.holds (row : Row) (s t : Slots) := Agree row.hidden s t ∧ Held row.bindings s t

structure Edit (row : Row) (i j : Instr) where
  dest : Nat
  after : Row
  ready : Point → Bool
  left : ordinary i
  right : ordinary j
  runs : ∀ {facts s t policy mem}, ready facts → Holds facts s → row.holds s t → ∃ a b,
    perform i policy s mem = .ok ⟨dest,a,mem⟩ ∧ perform j policy t mem = .ok ⟨dest,b,mem⟩ ∧ after.holds a b

private theorem inserted (m : Hidden) (d : Nat) : m.covered (m.insert d) := by
  simp [Hidden.covered,List.all_eq_true,List.mem_insert_iff]
  exact fun _ h => .inr h

private theorem omitted (same : Agree m s t) (old : Hidden.Inert s[d]!) (fresh : Hidden.Inert v) :
    Agree (m.insert d) (s.set! d v) t := by
  unfold Agree
  rw [Hidden.overwrite _ fresh old (by simp)]
  exact same.widen (inserted m d)

private theorem cleanSlot (clean : release v = id) : Hidden.Inert (some v) := by
  simp [Hidden.Inert,Hidden.forget,clean]

private theorem stepped (hit : runOp policy s mem op = .ok ⟨true,a,mem⟩) :
    perform (.step op y n) policy s mem = .ok ⟨y,a,mem⟩ := by simp only [perform,hit,Except.map,↓reduceIte]

private def skip (r : Row) (op : Op) (d y n : Nat) (action : ordinary (.step op y n)) (test : Point → Bool)
    (effect : ∀ {f s policy mem}, free f d → test f → Holds f s → ∃ v,
      Hidden.Inert v ∧ runOp policy s mem op = .ok ⟨true,s.set! d v,mem⟩) :
    Edit r (.step op y n) (.jump y) where
  dest := y
  after := ⟨r.hidden.insert d,retained r.bindings (.step op y n) (.jump y)⟩
  ready := fun f => free f d && test f
  left := action
  right := rfl
  runs := by
    intro f s t policy mem ready known pair
    obtain ⟨vacated,tested⟩ := Bool.and_eq_true_iff.mp ready
    obtain ⟨v,quiet,raw⟩ := effect (policy := policy) (mem := mem) vacated tested known
    have before := stepped (y := y) (n := n) raw
    have after_ : perform (.jump y) policy t mem = .ok ⟨y,t,mem⟩ := rfl
    exact ⟨_,_,before,rfl,omitted pair.1 (inert known vacated) quiet,pair.2.retained before after_⟩

def fill (r : Row) (d src count y n : Nat) : Edit r (.step (.object (.fill d src count)) y n) (.jump y) :=
  skip r _ d y n rfl (fun f => occupied f src && free f src) (by
    intro _ _ _ _ _ test known
    obtain ⟨present,plain⟩ := Bool.and_eq_true_iff.mp test
    obtain ⟨v,at_⟩ := read known present
    refine ⟨_,cleanSlot ((clean known plain at_).replicate (n := count)).release,?_⟩
    simp only [runOp,objectOp,at_,bind,Except.bind,pure,Except.pure])

def clear (r : Row) (d y n : Nat) : Edit r (.step (.clear d) y n) (.jump y) :=
  skip r _ d y n rfl (fun _ => true) (by intros; exact ⟨none,rfl,rfl⟩)

def drop (r : Row) (d y n : Nat) : Edit r (.step (.drop d) y n) (.jump y) :=
  skip r _ d y n rfl (fun f => occupied f d) (by
    intro _ _ _ _ plain active known
    obtain ⟨v,at_⟩ := read known active
    exact ⟨none,rfl,by simp only [runOp,at_,bind,Except.bind,pure,Except.pure,(clean known plain at_).release,id_eq]⟩)

def borrow (r : Row) (ref root : Nat) (k : UInt64) (d y n : Nat)
    (hit : home? r.bindings root (some k.toNat) = some d) :
    Edit r (.step (.borrowCell ref root (.lit k)) y n) (.jump y) where
  dest := y
  after := ⟨r.hidden.insert ref,⟨ref,none,d⟩ :: retained r.bindings (.step (.borrowCell ref root (.lit k)) y n) (.jump y)⟩
  ready := (free · ref)
  left := rfl
  right := rfl
  runs := by
    intro f s t policy mem plain known pair
    obtain ⟨v,⟨xs,owner,item⟩,home⟩ := pair.2.found hit
    have raw : runOp policy s mem (.borrowCell ref root (.lit k)) =
        .ok ⟨true,s.set! ref (some (.reference v)),mem⟩ := by
      simp only [runOp,readArg,owner,item,bind,Except.bind,pure,Except.pure]
    have before := stepped (y := y) (n := n) raw
    have after_ : perform (.jump y) policy t mem = .ok ⟨y,t,mem⟩ := rfl
    have same := omitted pair.1 (inert known plain) (cleanSlot (v := .reference v) (by funext m; simp [release]))
    refine ⟨_,_,before,rfl,same,List.forall_mem_cons.mpr ⟨?_,pair.2.retained before after_⟩⟩
    exact ⟨v,liveAt_set_self (inside known plain) _,home⟩

private theorem keepSlot (hit : liveAt s d = .ok v) : s.set! d (some v) = s := by
  have value := liveAt_iff.mp hit
  have room := Ownership.inFrame value
  rw [getElem!_pos s d room] at value
  simp [Array.set!_eq_setIfInBounds,Array.setIfInBounds,room,←value]

def project (r : Row) (d ref y n : Nat) (hit : home? r.bindings ref none = some d) :
    Edit r (.step (.scalar d (.project ref ⟨true,[]⟩)) y n) (.jump y) where
  dest := y
  after := ⟨r.hidden.reveal d,retained r.bindings (.step (.scalar d (.project ref ⟨true,[]⟩)) y n) (.jump y)⟩
  ready := fun _ => true
  left := rfl
  right := rfl
  runs := by
    intro f s t policy mem _ _ pair
    obtain ⟨v,ptr,home⟩ := pair.2.found hit
    have raw : runOp policy s mem (.scalar d (.project ref ⟨true,[]⟩)) =
        .ok ⟨true,s.set! d (some v),mem⟩ := by
      change liveAt s ref = .ok (.reference v) at ptr
      simp only [runOp,scalarResult,readPlace,readRoot,readFields,ptr,List.reverse_nil,List.foldlM_nil,
        bind,Except.bind,pure,Except.pure,↓reduceIte]
    have before := stepped (y := y) (n := n) raw
    have after_ : perform (.jump y) policy t mem = .ok ⟨y,t,mem⟩ := rfl
    have same := pair.1.set d (some v)
    rw [keepSlot home] at same
    exact ⟨_,_,before,rfl,same,pair.2.retained before after_⟩

def copy (word : Bool) (d src : Nat) : Op :=
  if word then .set d (.reg src) else .scalar d (.copy src)

private theorem copied {word : Bool} (read : liveAt t item = .ok v) (typed : word → ∃ w, v = .word w) :
    runOp policy t mem (copy word home item) = .ok ⟨true,t.set! home (some v),mem⟩ := by
  cases word
  · simp only [copy,Bool.false_eq_true,↓reduceIte,runOp,scalarResult,read,bind,Except.bind,pure,Except.pure]
  · obtain ⟨w,rfl⟩ := typed rfl
    simp only [copy,↓reduceIte,runOp,readArg,read,bind,Except.bind,pure,Except.pure]

open FrameOccupancy.Composition in
def exchange (r : Row) (root : Nat) (k : UInt64) (item home y n : Nat) (word : Bool) :
    Edit r (.step (.exchange root (.lit k) item) y n) (.step (copy word home item) y y) where
  dest := y
  after := ⟨((r.hidden.insert root).insert item).insert home,written r.bindings root k.toNat item home⟩
  ready := fun f => decide (root ≠ item ∧ r.hidden.visible item ∧ free f root ∧ free f item ∧ free f home ∧
    occupied f item ∧ contains f root k.toNat ∧ (word → WordOperand f.shape.get (.reg item)))
  left := rfl
  right := by cases word <;> rfl
  runs := by
    intro f s t policy mem ready known pair
    obtain ⟨distinct,passed,array,src,dst,live,at_,typed⟩ := of_decide_eq_true ready
    obtain ⟨xs,old,arr,hit⟩ := element known at_
    obtain ⟨v,read⟩ := read known live
    have tv := (pair.1.live passed).symm.trans read
    have isWord : word → ∃ w, v = .word w := by
      intro w
      obtain ⟨_,shapes⟩ := known.typed
      obtain ⟨_,other,tag⟩ := shapes.operand (typed w)
      cases tag
      exact ⟨_,Except.ok.inj (read.symm.trans other)⟩
    have cleanItem := clean known src read
    obtain ⟨updated,erased⟩ := (clean known array arr).exchange cleanItem hit
    have raw : runOp policy s mem (.exchange root (.lit k) item) = .ok
        ⟨true,(s.set! root (some (.record (xs.set k.toNat v)))).set! item (some old),mem⟩ := by
      simp only [runOp,arr,readArg,hit,read,bind,Except.bind,pure,Except.pure]
    have toHome := copied (policy := policy) (mem := mem) (home := home) tv isWord
    have first := omitted pair.1 (inert known array) (cleanSlot updated.release)
    have still : Hidden.Inert (s.set! root (some (.record (xs.set k.toNat v))))[item]! := by
      simpa [CallInventory.value_eq_join,Array.set!_eq_setIfInBounds,distinct] using inert known src
    have second := omitted first still (cleanSlot erased.release)
    have third := omitted (show Agree _ _ _ from Eq.symm second)
      (pair.1.inert (inert known dst)) (cleanSlot cleanItem.release)
    exact ⟨_,_,stepped raw,stepped toHome,Eq.symm third,
      pair.2.written arr hit distinct (pair.1.size ▸ inside known dst)⟩

end Vive.Compiler.Optimization.ScalarArray
