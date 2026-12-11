-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.ScalarArray.Copies

/-! Pair an individual array edit with the instruction that replaces it.
    Each accepted edit specifies its successor and the new frame relation. -/

namespace Vive.Compiler.Optimization.ScalarArray
open Core Reference Correspondence.Frame

structure Row where
  hidden : Hidden
  bindings : Bindings
  deriving DecidableEq, Inhabited

def Row.holds (row : Row) (s t : Slots) := Agree row.hidden s t ∧ Held row.bindings s t

structure Edit (row : Row) (i j : Instr) where
  dest : Nat
  after : Row
  ready : Point → Homes.Facts → Bool
  left : ordinary i
  right : ordinary j
  runs : ∀ {facts copies s t policy mem}, ready facts copies → Homes.Holds copies t → Holds facts s → row.holds s t → ∃ a b,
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
  ready := fun f _ => free f d && test f
  left := action
  right := rfl
  runs := by
    intro f _ s t policy mem ready _ known pair
    obtain ⟨vacated,tested⟩ := Bool.and_eq_true_iff.mp ready
    obtain ⟨v,quiet,raw⟩ := effect (policy := policy) (mem := mem) vacated tested known
    have before := stepped (y := y) (n := n) raw
    have after_ : perform (.jump y) policy t mem = .ok ⟨y,t,mem⟩ := rfl
    exact ⟨_,_,before,rfl,omitted pair.1 (inert known vacated) quiet,pair.2.retained before after_⟩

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
  ready := fun f _ => free f ref
  left := rfl
  right := rfl
  runs := by
    intro f _ s t policy mem plain _ known pair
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

private theorem projected (ptr : liveAt s ref = .ok (.reference v)) :
    perform (.step (.scalar d (.project ref ⟨true,[]⟩)) y n) policy s mem =
    .ok ⟨y,s.set! d (some v),mem⟩ := by
  apply stepped
  simp only [runOp,scalarResult,readPlace,readRoot,readFields,ptr,List.reverse_nil,List.foldlM_nil,
    bind,Except.bind,pure,Except.pure,↓reduceIte]

def project (r : Row) (d ref y n : Nat) (hit : home? r.bindings ref none = some d) :
    Edit r (.step (.scalar d (.project ref ⟨true,[]⟩)) y n) (.jump y) where
  dest := y
  after := ⟨r.hidden.reveal d,retained r.bindings (.step (.scalar d (.project ref ⟨true,[]⟩)) y n) (.jump y)⟩
  ready := fun _ _ => true
  left := rfl
  right := rfl
  runs := by
    intro f _ s t policy mem _ _ _ pair
    obtain ⟨v,ptr,home⟩ := pair.2.found hit
    have before := projected (policy := policy) (mem := mem) (d := d) (y := y) (n := n) ptr
    have after_ : perform (.jump y) policy t mem = .ok ⟨y,t,mem⟩ := rfl
    have same := pair.1.set d (some v)
    rw [keepSlot home] at same
    exact ⟨_,_,before,rfl,same,pair.2.retained before after_⟩

def projectCopy (r : Row) (d ref home y n : Nat) (c : Copy) (hit : home? r.bindings ref none = some home) :
    Edit r (.step (.scalar d (.project ref ⟨true,[]⟩)) y n) (.step (c.op d) y y) where
  dest := y
  after := ⟨r.hidden.reveal d,retained r.bindings (.step (.scalar d (.project ref ⟨true,[]⟩)) y n) (.step (c.op d) y y)⟩
  ready := fun f copies => c.fromLoan f copies home ref
  left := rfl
  right := by cases c <;> rfl
  runs := by
    intro f _ s t policy mem ready extra known pair
    obtain ⟨v,ptr,at_⟩ := pair.2.found hit
    have before := projected (policy := policy) (mem := mem) (d := d) (y := y) (n := n) ptr
    have raw := c.loan (policy := policy) (mem := mem) (d := d) ready known extra ptr at_
    have after_ := stepped (y := y) (n := y) raw
    exact ⟨_,_,before,after_,pair.1.set d (some v),pair.2.retained before after_⟩

/-- Either a fill or an exchange can supply the value of a cell. -/
structure Update (row : Row) (root index src : Nat) (op : Op) (y n : Nat) where
  after : Row
  ready : Point → Bool
  left : ordinary (.step op y n)
  step : ∀ {facts s t policy mem}, ready facts → Holds facts s → row.holds s t → ∃ v a,
    liveAt s src = .ok v ∧ Clean v ∧ perform (.step op y n) policy s mem = .ok ⟨y,a,mem⟩ ∧
    after.holds a t ∧ ∃ xs, liveAt a root = .ok (.record xs) ∧ xs[index]? = some v

def Update.omit (u : Update r root index src op y n) : Edit r (.step op y n) (.jump y) where
  dest := y
  after := u.after
  ready := fun f _ => u.ready f
  left := u.left
  right := rfl
  runs := by
    intro _ _ _ _ policy mem ready _ known pair
    obtain ⟨_,_,_,_,stepped,same,_⟩ := u.step (policy := policy) (mem := mem) ready known pair
    exact ⟨_,_,stepped,rfl,same⟩

def Update.save (u : Update r root index src op y n) (home : Nat) (c : Copy) :
    Edit r (.step op y n) (.step (c.op home) y y) where
  dest := y
  after := ⟨u.after.hidden.insert home,saved u.after.bindings root index home⟩
  ready := fun f _ => u.ready f && free f home && c.fromSlot f r.hidden src
  left := u.left
  right := by cases c <;> rfl
  runs := by
    intro f _ s t policy mem ready _ known pair
    simp only [Bool.and_eq_true] at ready
    obtain ⟨⟨accepted,plain⟩,checked⟩ := ready
    obtain ⟨v,a,at_,quiet,before,⟨same,held⟩,cell⟩ := u.step (policy := policy) (mem := mem) accepted known pair
    have after_ := c.slot (policy := policy) (mem := mem) (d := home) checked known pair.1 at_
    have equal := omitted (show Agree _ _ _ from Eq.symm same)
      (pair.1.inert (inert known plain)) (cleanSlot quiet.release)
    exact ⟨_,_,before,stepped after_,Eq.symm equal,held.saved cell (pair.1.size ▸ inside known plain)⟩

def fill (r : Row) (root index src count y n : Nat) :
    Update r root index src (.object (.fill root src count)) y n where
  after := ⟨r.hidden.insert root,retained r.bindings (.step (.object (.fill root src count)) y n) (.jump y)⟩
  ready := fun f => decide (index < count ∧ free f root ∧ free f src ∧ occupied f src)
  left := rfl
  step := by
    intro _ s t policy mem ready known pair
    obtain ⟨bound,array,plain,live⟩ := of_decide_eq_true ready
    obtain ⟨v,at_⟩ := read known live
    have raw : runOp policy s mem (.object (.fill root src count)) =
        .ok ⟨true,s.set! root (some (.record (List.replicate count v))),mem⟩ := by
      simp only [runOp,objectOp,at_,bind,Except.bind,pure,Except.pure]
    have before := stepped (y := y) (n := n) raw
    have quiet := clean known plain at_
    have same := omitted pair.1 (inert known array) (cleanSlot (quiet.replicate (n := count)).release)
    have unchanged : perform (.jump y) policy t mem = .ok ⟨y,t,mem⟩ := rfl
    exact ⟨_,_,at_,quiet,before,⟨same,pair.2.retained before unchanged⟩,
      _,liveAt_set_self (inside known array) _,by simp [bound]⟩

def exchange (r : Row) (root : Nat) (k : UInt64) (item y n : Nat) :
    Update r root k.toNat item (.exchange root (.lit k) item) y n where
  after := ⟨(r.hidden.insert root).insert item,untouched r.bindings root k.toNat item⟩
  ready := fun f => decide (root ≠ item ∧ free f root ∧ free f item ∧ occupied f item ∧ contains f root k.toNat)
  left := rfl
  step := by
    intro f s t policy mem ready known pair
    obtain ⟨distinct,array,src,live,at_⟩ := of_decide_eq_true ready
    obtain ⟨xs,old,arr,hit⟩ := element known at_
    obtain ⟨v,read⟩ := read known live
    have cleanItem := clean known src read
    obtain ⟨updated,erased⟩ := (clean known array arr).exchange cleanItem hit
    have raw : runOp policy s mem (.exchange root (.lit k) item) = .ok
        ⟨true,(s.set! root (some (.record (xs.set k.toNat v)))).set! item (some old),mem⟩ := by
      simp only [runOp,arr,readArg,hit,read,bind,Except.bind,pure,Except.pure]
    have first := omitted pair.1 (inert known array) (cleanSlot updated.release)
    have still : Hidden.Inert (s.set! root (some (.record (xs.set k.toNat v))))[item]! := by
      simpa [CallInventory.value_eq_join,Array.set!_eq_setIfInBounds,distinct] using inert known src
    have same := omitted first still (cleanSlot erased.release)
    exact ⟨_,_,read,cleanItem,stepped raw,⟨same,pair.2.untouched arr⟩,
      _,(liveAt_set_other distinct.symm).trans (liveAt_set_self (inside known array) _),
      List.getElem?_set_self (List.getElem?_eq_some_iff.mp hit).1⟩

end Vive.Compiler.Optimization.ScalarArray
