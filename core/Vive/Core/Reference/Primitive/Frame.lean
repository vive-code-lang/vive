-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Primitive.Eval

/-! Bound writes and account for the size of the frame on both ordinary exits. -/
namespace Vive.Core

open Reference

theorem Reference.alloc_frame (raw : runOp policy s mem (.alloc d size) = .ok out) :
    ∃ n, readArg s size = .ok n ∧
      ((out.ok = false ∧ out.slots = s) ∨
       (out.ok = true ∧ ∃ id, out.slots = s.set! d (some (.owner id (Array.replicate n.toNat 0))))) := by
  obtain ⟨n,read,done⟩ := Result.bind_ok raw
  refine ⟨n,read,?_⟩
  unfold newOwner at done
  cases allowance : Reference.request policy mem n.toNat with
  | mk allowed fresh =>
    cases allowed <;> simp [allowance,bind,Except.bind,pure,Except.pure] at done <;> subst out
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,_,rfl⟩

private theorem fold_size {f : Slots → α → Slots} (fixed : ∀ s a, (f s a).size = s.size)
    (xs : List α) (s : Slots) : (xs.foldl f s).size = s.size := by
  induction xs generalizing s with
  | nil => rfl
  | cons a rest ih => exact (ih _).trans (fixed s a)

private theorem new_owner_frame (raw : newOwner policy s mem d n init = .ok out) :
    out.slots = s ∨ ∃ value, out.slots = s.set! d value := by
  unfold newOwner at raw
  cases got : Reference.request policy mem n with
  | mk allowed fresh =>
    cases allowed <;> simp [got,pure,Except.pure] at raw
    · cases raw; exact Or.inl rfl
    · cases made : init () <;> simp [made,bind,Except.bind] at raw
      subst out
      exact Or.inr ⟨_,rfl⟩

theorem Reference.from_words_frame (raw : runOp policy s mem (.fromWords d items) = .ok out) :
    out.slots = s ∨ ∃ value, out.slots = s.set! d value :=
  new_owner_frame (policy := policy) (mem := mem) (n := items.length)
    (init := fun _ => items.toArray.mapM (readArg s)) raw

theorem Reference.from_words_allocated (raw : runOp policy s mem (.fromWords d items) = .ok out)
    (ok : out.ok = true) :
    ∃ id cells, cells.size = items.length ∧ out.slots = s.set! d (some (.owner id cells)) := by
  have length (xs : List Arg) (ys : List UInt64) (read : xs.mapM (readArg s) = .ok ys) :
      ys.length = xs.length := by
    induction xs generalizing ys with
    | nil => cases read; rfl
    | cons a xs ih =>
      rw [List.mapM_cons] at read
      obtain ⟨_,_,rest⟩ := Result.bind_ok read
      obtain ⟨_,tail,done⟩ := Result.bind_ok rest
      cases done
      simp only [List.length_cons, ih _ tail]
  unfold runOp newOwner at raw
  cases got : Reference.request policy mem items.length with
  | mk allowed fresh =>
    cases allowed <;> simp only [got,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,pure,Except.pure] at raw
    · cases raw; contradiction
    · cases read : items.toArray.mapM (readArg s) <;> simp [read,bind,Except.bind] at raw
      rename_i cells
      subst out
      refine ⟨_,cells,?_,rfl⟩
      rw [Array.mapM_eq_mapM_toList,List.toList_toArray] at read
      cases found : items.mapM (readArg s) <;> simp only [found,Functor.map,Except.map,Except.ok.injEq,reduceCtorEq] at read
      rw [← read,List.size_toArray]
      exact length items _ found

/-- A successful reserve covers the requested length for an owner.
    A buffer reservation changes capacity and does not create live elements. -/
theorem Reference.reserved (raw : runOp policy s mem (.reserve d arg) = .ok out)
    (ok : out.ok = true) (bound : d < s.size) :
    ∃ n, readArg s arg = .ok n ∧
      (match out.slots[d]?.join with
      | some (.owner _ cells) => n.toNat ≤ cells.size
      | some (.buffer ..) | some (.indexed ..) => True
      | _ => False) := by
  obtain ⟨v,live,more⟩ := Result.bind_ok raw
  have atSlot : s[d]?.join = some v := by
    unfold liveAt at live
    split at live <;> simp_all
  cases v <;> try contradiction
  all_goals
    obtain ⟨n,read,done⟩ := Result.bind_ok more
    refine ⟨n,read,?_⟩
    dsimp only at done
    split at done
    · cases done; simp only [atSlot] <;> assumption
    · split at done
      · cases done; contradiction
      · cases done
        simp [bound,Array.set!_eq_setIfInBounds,IndexedBuffer.extend] <;> omega

private theorem new_owner_size (raw : newOwner policy s mem d n init = .ok out) : out.slots.size = s.size := by
  rcases new_owner_frame raw with same | ⟨v, same⟩ <;> simp [same, Array.set!_eq_setIfInBounds]

private theorem clear_size (xs : List Nat) (s : Slots) :
    (xs.foldl (fun s i => s.set! i none) s).size = s.size :=
  fold_size (fun s a => by simp [Array.set!_eq_setIfInBounds]) xs s

private theorem fields_size (xs : List (Nat × Value)) (s : Slots) :
    (xs.foldl (fun (s : Slots) (i,v) => s.set! i v) s).size = s.size :=
  fold_size (fun s a => by cases a; simp [Array.set!_eq_setIfInBounds]) xs s

private theorem size_set (s : Slots) (d : Nat) (v : Option Value) : (s.set! d v).size = s.size := by
  simp [Array.set!_eq_setIfInBounds]

/-- Object access cannot change a neighboring register, on either edge. -/
theorem Reference.object_frame {op : ObjectOp Nat Arg}
    (raw : runOp policy s mem (.object op) = .ok out) (away : i ∉ op.slotWrites) :
    out.slots[i]? = s[i]? := by
  suffices fit : Result.Ensures (fun out : Effect => out.slots[i]? = s[i]?) (objectOp s mem op) by
    unfold Result.Ensures at fit
    exact fit out raw
  cases op <;> simp [ObjectOp.slotWrites, ObjectOp.destination] at away
  all_goals simp only [objectOp]
  all_goals
    repeat' first
      | intro _
      | simp (disch := omega) only [Result.ensures_bind, Result.ensures_pure, Result.ensures_throw,
          Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne]
      | split

theorem Reference.host_field_same (eq : liveAt s x = liveAt s y) :
    runOp policy s mem (.host (.field d x recName field index)) =
      runOp policy s mem (.host (.field d y recName field index)) := by
  simp only [runOp,hostOp,hostResult,HostView.Operation.destination,eq]

theorem Reference.host_get_same (item : liveAt s x = liveAt s y) (index : readArg s i = readArg s j) :
    runOp policy s mem (.host (.get d x i)) = runOp policy s mem (.host (.get d y j)) := by
  simp only [runOp,hostOp,hostResult,HostView.Operation.destination,item,index]

theorem Reference.textEq_same (a : liveAt s x = liveAt s u) (b : liveAt s y = liveAt s v) :
    runOp policy s mem (.host (.textEq x y)) = runOp policy s mem (.host (.textEq u v)) := by
  simp only [runOp,hostOp,hostResult,readByteView,HostView.Operation.destination,a,b]

/-- Host accessors inspect immutable input and can replace only their named destination. -/
theorem Reference.host_frame {h : HostView.Op} (raw : runOp policy s mem (.host h) = .ok out) :
    out.mem = mem ∧ (out.slots = s ∨ ∃ d v, h.destination = some d ∧ out.slots = s.set! d (some v)) := by
  cases result : hostResult s mem h with
  | error err => simp [runOp,hostOp,result,bind,Except.bind] at raw
  | ok pair =>
    obtain ⟨ok,value⟩ := pair
    cases dest : h.destination <;> cases value <;>
      simp [runOp,hostOp,result,dest,bind,Except.bind,pure,Except.pure] at raw <;>
      subst out <;> simp [dest]
    exact Or.inr ⟨_, rfl⟩

set_option maxHeartbeats 1000000 in
theorem Reference.run_size (raw : runOp policy s mem op = .ok out) : out.slots.size = s.size := by
  suffices fit : Result.Ensures (fun out : Effect => out.slots.size = s.size) (runOp policy s mem op) by
    unfold Result.Ensures at fit
    exact fit out raw
  cases op
  case' destination access => cases access <;> simp only [runOp, destinationOp]
  case' object access => cases access <;> simp only [runOp, objectOp]
  case alloc d size =>
    simp only [runOp,Result.ensures_bind]
    intro n _
    unfold Result.Ensures
    intro out actual
    exact new_owner_size (policy := policy) (mem := mem) (d := d) (n := n.toNat)
      (init := fun _ => pure (Array.replicate n.toNat 0)) actual
  case fromWords d items =>
    unfold Result.Ensures
    intro out actual
    exact new_owner_size (policy := policy) (mem := mem) (d := d) (n := items.length)
      (init := fun _ => items.toArray.mapM (readArg s)) actual
  case host h =>
    unfold Result.Ensures
    intro result ran
    rcases (Reference.host_frame ran).2 with unchanged | ⟨d,v,_,changed⟩
    · simp [unchanged]
    · simp [changed, size_set]
  all_goals try simp only [runOp,Result.ensures_bind,Result.ensures_pure,Result.ensures_throw]
  all_goals
    iterate 7
      all_goals try intros
      all_goals try simp only [Result.ensures_bind,Result.ensures_pure,Result.ensures_throw,size_set,clear_size,fields_size]
      all_goals try split
  all_goals try solve | simp only [Result.ensures_bind,Result.ensures_pure,Result.ensures_throw,size_set,clear_size,fields_size]
  all_goals exact fold_size (fun s a => by cases a; simp [Array.set!_eq_setIfInBounds]) _ _

end Vive.Core
