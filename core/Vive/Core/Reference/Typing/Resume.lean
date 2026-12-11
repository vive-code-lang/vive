-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ReturnInventory
import Vive.Core.Reference.Typing.Application

/-! Restoration of a typed caller, including repeated actuals and
    borrowed byte windows. Returned values follow declaration order. -/
namespace Vive.Core.Reference.Typed
open Typing

variable {resources : Resources}

variable {i j : Nat} {slot : Slot} {d : Proc} {xs : List Nat}

theorem borrowed_formal (sig : Signature (env p d plan)) (formal : d.args[j]? = some slot)
    (kind : slot.ty.isBorrowed) :
    (slot.live = true ↔ slot.origins = none) ∧ (slot.live → d.liveOnExit ok slot) := by
  obtain ⟨_, _, _, _, _, _, _, slots⟩ := sig
  have inside := (List.getElem?_eq_some_iff.mp formal).1
  have hit : (slot,j) ∈ (env p d plan).slots.toList.zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (by simpa [env, Proc.slots, List.getElem?_append_left inside] using formal)
  obtain ⟨_, roots, _, rules⟩ := slots _ hit
  have noScope : slot.ty.scopedRoots? p.records = none := by
    cases type_ : slot.ty <;> rw [type_] at kind <;> first | rfl | contradiction
  simp only [RootsMatch, env, noScope] at roots
  simp only [env, inside, if_true] at rules
  have no (live : slot.live) : slot.origins = none := by
    cases origin : slot.origins
    · rfl
    · have empty := (roots (by simp [origin])).2.1
      rw [live] at empty
      contradiction
  refine ⟨⟨no, fun absent => (rules.1 ⟨kind, by simp [absent]⟩).1⟩, ?_⟩
  intro live
  obtain ⟨_, yes, no_⟩ := rules.1 ⟨kind, by simp [no live]⟩
  cases ok <;> simp [Proc.liveOnExit, yes, no_]

private theorem byte_borrowed (byte : Ty.isByteView ty) : ty.isBorrowed := by cases ty <;> first | rfl | contradiction

private theorem parents (sig : Signature (env p d plan)) (app : Application g d [] xs ws)
    (prep : prepareCall s xs ws = .ok (some (values, views)))
    (out : Parameters rs d (d.liveOnExit ok) returned) (caller : Realizes g f s) :
    Parameters rs d (d.liveOnExit ok) (restoreParents views returned) := by
  obtain ⟨_, _, _, pos, _, regions⟩ := prepare_regions prep _ (caller.windowRegions app)
  apply out.views views regions
  rw [pos]
  intro j window a hit
  obtain ⟨live, byte⟩ := window_formal app (List.mem_reverse.mp window) hit
  exact ⟨(borrowed_formal sig hit (byte_borrowed byte)).2 live, byte⟩

private theorem capture_none : capture g d xs i slot ok = none ↔
    d.liveOnExit ok slot ∧ slot.origins = none ∧ slot.ty.isBorrowed := by
  cases live : d.liveOnExit ok slot <;> cases origin : slot.origins <;>
    simp [capture, formalRoots, origins, live, origin]

private def retained (g : Env) (f : Frame) (i : Nat) := (g.ty i).isBorrowed ∧ Holds f i true

/-- All aliases of an already-live borrowed input leave its abstract
    context intact. Its concrete return may restore the parent descriptor. -/
private theorem retained_iff (sig : Signature (env p d plan)) (app : Application g d [] xs ws)
    (actual : xs[j]? = some i) (formal : d.args[j]? = some slot)
    (state : Realizes g f s) (live : Holds f i slot.live) :
    capture g d xs i slot ok = none ↔ retained g f i := by
  rw [capture_none, retained, (actual_layout (rs := p.records) app actual formal).2]
  constructor
  · rintro ⟨_, none_, kind⟩
    have yes := (borrowed_formal (ok := ok) sig formal kind).1.mpr none_
    rw [yes] at live
    exact ⟨kind, live⟩
  · rintro ⟨kind, active⟩
    have present := (state.presence live).symm.trans (state.presence active)
    obtain ⟨none_, yes⟩ := borrowed_formal (ok := ok) sig formal kind
    exact ⟨yes present, none_.mp present, kind⟩

private theorem captured (h : capture g d xs i slot ok = some next) (v : Payload rs ty (d.liveOnExit ok slot) x) :
    Cell rs ty next x := by
  cases has : d.liveOnExit ok slot <;> simp only [capture, has, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte] at h
  · cases h
    have absent := v.present
    rw [has] at absent
    cases x <;> first | contradiction | exact .vacant
  · obtain ⟨_, rfl, typed⟩ := v.get has
    apply Cell.live _ typed
    split at h
    · cases h; unfold issued; split <;> rfl
    · split at h <;> cases h
      rfl

private theorem Realizes.retained (st : Realizes g f s) (active : Holds f i true)
    (p : Payload g.records (g.ty i) true v) :
    Realizes g f (s.set! i v) := by
  obtain ⟨slot, hit, live⟩ := active
  obtain ⟨bound, rfl⟩ := Array.getElem?_eq_some_iff.mp hit
  obtain ⟨_, rfl, typed⟩ := p.get rfl
  simpa [Array.setIfInBounds, bound] using st.write live typed


private def Write [Resources] (g : Env) (before : Frame) (d : Proc) (all_ : List Nat) (ok : Bool)
    (i : Nat) (slot : Slot) (v : Option Value) :=
  Payload g.records (g.ty i) (d.liveOnExit ok slot) v ∧
    (capture g d all_ i slot ok = none ↔ retained g before i)

private theorem writeback (args : List Nat) (formals : List Slot) (j : Nat) (values : Slots)
    (same : args.length = formals.length) (seen : Realizes g f s)
    (held : ∀ i, retained g before i → Holds f i true)
    (valid : ∀ k i a, args[k]? = some i → formals[k]? = some a →
      Write g before d xs ok i a values[j+k]!) :
    let writes := (args.zip formals).filterMap fun (i,a) => (capture g d xs i a ok).map (i,·)
    Realizes g (writes.foldl (fun f (i,v) => f.setIfInBounds i v) f)
      ((args.zipIdx j).foldl (fun s (i,k) => s.set! i values[k]!) s) := by
  induction args generalizing formals j f s with
  | nil => exact seen
  | cons i args ih =>
    cases formals with
    | nil => simp at same
    | cons a formals =>
      obtain ⟨payload, retained_⟩ := valid 0 i a rfl rfl
      change Payload g.records (g.ty i) (d.liveOnExit ok a) values[j]! at payload
      have rest : ∀ k i a, args[k]? = some i → formals[k]? = some a →
          Write g before d xs ok i a values[j+1+k]! := by
        intro k i a actual formal
        simpa only [Nat.add_assoc, Nat.add_comm 1 k] using valid (k+1) i a actual formal
      have same_ := Nat.succ.inj same
      simp only [List.zip_cons_cons, List.zipIdx_cons, List.filterMap_cons, List.foldl_cons]
      cases write : capture g d xs i a ok
      · have yes := (capture_none.mp write).1
        rw [yes] at payload
        exact ih _ (j+1) same_ (seen.retained (held i (retained_.mp write)) payload) held rest
      · have after := seen.put (captured write payload)
        apply ih _ (j+1) same_ after _ rest
        intro k shared
        have outside : i ≠ k := by
          rintro rfl
          have absent := retained_.mpr shared
          rw [write] at absent
          contradiction
        simpa only [Holds, Array.getElem?_setIfInBounds_ne outside] using held k shared

/-- On either declared exit, the restored procedure frame realizes
    the caller's transfer rule. This includes reborrows, window-parent
    restoration and repeated scalar or borrowed actual positions. -/
theorem Realizes.resume {returned : Slots} (sig : Signature (env p d plan)) (app : Application g d [] xs ws)
    (target : g.callee name = some d) (reads : Reads g f (.call name [] xs ws)) (caller : Realizes g f s)
    (prep : prepareCall s xs ws = .ok (some (values, views)))
    (out : Parameters g.records d (d.liveOnExit ok) returned) :
    Realizes g (result g f (.call name [] xs ws) ok)
      (restoreArgs (moveArgs s xs) xs (restoreParents views returned)) := by
  have actuals_ := parents sig app prep out caller
  rw [ReturnInventory.restore_moved]
  simp only [result, updates, target, Option.getD_some, restoreArgs]
  apply writeback (before := f) xs d.args 0 (restoreParents views returned) app.2.1 caller (fun _ live => live.2)
  intro k i a actual formal
  simp only [Nat.zero_add]
  exact ⟨(actuals_ k a formal).cast (actual_layout app actual formal).1.symm,
    retained_iff sig app actual formal caller (actual_live target reads actual formal)⟩

end Vive.Core.Reference.Typed
