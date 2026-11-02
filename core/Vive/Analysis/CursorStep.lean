import Vive.Analysis.CursorOrder

namespace Vive.Analysis.Cursor

open System

deriving instance DecidableEq, Hashable for Cmp

/-- The part of one machine step that can change a tracked order relation. -/
inductive Change where
  | keep | forgetAll
  | frame (writes : List Nat)
  | write (dst : Nat)
  | assign (dst : Nat) (a : Arg)
  | increment (dst : Nat) (a : Arg)
  | compare (cmp : Cmp) (a b : Arg) (ok : Bool)
  | access (dst owner : Nat) (index : Arg)
  | store (owner : Nat) (index : Arg)
  deriving DecidableEq, Hashable

def Change.permits : Change → State → State → Prop
  | .keep, x, y => y = x
  | .forgetAll, _, _ => True
  | .frame writes, x, y => CallEffects.Preserves writes x y
  | .write d, x, y => Others d x y
  | .assign d a, x, y => Others d x y ∧ value y (.reg d) = value x a
  | .increment d a, x, y => Others d x y ∧ value y (.reg d) = value x a + 1
  | .compare c a b ok, x, y => y = x ∧ c.eval (value x a) (value x b) = ok
  | .access d s i, x, y => Others d x y ∧ (Term.word i).val y < (Term.size s).val y
  | .store s i, x, y => (∀ t : Term, t.val y = t.val x) ∧ (Term.word i).val y < (Term.size s).val y

private def addition (d : Nat) (a b : Arg) : Change :=
  if b = .lit 1 then .increment d a else if a = .lit 1 then .increment d b else .write d

def changeOp (ok : Bool) : Op → Change
  | .set d a => .assign d a
  | .bin .add d a b => addition d a b
  | .bin _ d .. | .ctz d _ | .allocate d _ | .grow d _ | .release d | .clear d | .copy d .. => .write d
  | .test c a b => .compare c a b ok
  | .load d s i =>
    if ok && !((Term.word i).uses d || (Term.size s).uses d) then .access d s i else .write d
  | .store s i _ => if ok then .store s i else .write s
  | _ => .forgetAll

private theorem put_value (hit : x[d]? = some r) (v : Word) : value (putWord x d v) (.reg d) = v := by
  simp [value, Vive.Core.IR.Arg.eval, getWord?, putWord, hit]

private theorem bin_value (step : exec (.bin f d a b) x env = some (ok,y)) :
    value y (.reg d) = f.eval (value x a) (value x b) := by
  simp only [exec, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some,
    Option.some.injEq, Prod.mk.injEq] at step
  obtain ⟨r, hit, u, hu, v, hv, rfl, rfl⟩ := step
  simpa [value,hu,hv] using put_value hit (f.eval u v)

private theorem set_value (step : exec (.set d a) x env = some (ok,y)) :
    value y (.reg d) = value x a := by
  simp only [exec, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some,
    Option.some.injEq, Prod.mk.injEq] at step
  obtain ⟨r, hit, u, hu, rfl, rfl⟩ := step
  simpa [value,hu] using put_value hit u

private theorem store_others (step : exec (.store s i a) x env = some (ok,y)) : Others s x y := by
  simp only [exec, Option.bind_eq_bind, Option.bind_eq_some] at step
  obtain ⟨_,_,_,_,_,_,step⟩ := step
  split at step
  · contradiction
  · split at step <;> cases step
    · exact fun j ne => List.getElem?_set_ne ne.symm
    · exact fun _ _ => rfl

/-- Writing a cell preserves every word and owner length in the order domain. -/
private theorem store_terms (step : exec (.store s i a) x env = some (true,y)) (t : Term) : t.val y = t.val x := by
  cases t with
  | word w => simp [Term.val, value, (Bounds.store_keeps_facts step).2.2 w]
  | size slot =>
    by_cases atSlot : slot = s
    · subst slot
      obtain ⟨r,e,c,v,found,owner,_,_⟩ := Bounds.store_success_bound step
      obtain ⟨r',e',c',found',owner',size⟩ := (Bounds.store_keeps_facts step).2.1
        (slot := s) (n := c.size) ⟨r,e,c,found,owner,rfl⟩
      simp [Term.val, extent, found, owner, found', owner', size]
    · exact value_other (store_others step) (t := .size slot) (by simpa [Term.uses] using atSlot)

private theorem copy_others (step : exec (.copy d di s si n) x env = some (ok,y)) : Others d x y := by
  simp only [exec, Option.bind_eq_bind, Option.bind_eq_some] at step
  obtain ⟨_,_,_,_,_,_,_,_,_,_,step⟩ := step
  split at step
  · contradiction
  · split at step <;> cases step
    · exact fun j ne => List.getElem?_set_ne ne.symm
    · exact fun _ _ => rfl

theorem changeOp_sound {op : Op} (step : exec op x env = some (ok,y)) :
    (changeOp ok op).permits x y := by
  cases op with
  | set => exact ⟨(Bounds.write_slot_effect rfl step).1, set_value step⟩
  | ctz | clear | grow | release | allocate => exact (Bounds.write_slot_effect rfl step).1
  | bin f d a b =>
    have other := (Bounds.write_slot_effect (dst := d) rfl step).1
    cases f <;> try exact other
    simp only [changeOp, addition]
    split
    · rename_i rhs
      subst b
      exact ⟨other, by simpa [Vive.Core.IR.Bin.eval, value, Vive.Core.IR.Arg.eval] using bin_value step⟩
    · split
      · rename_i lhs
        subst a
        exact ⟨other, by simpa [Vive.Core.IR.Bin.eval, value, Vive.Core.IR.Arg.eval, UInt64.add_comm] using bin_value step⟩
      · exact other
  | test c a b =>
    simp only [exec, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some,
      Option.some.injEq, Prod.mk.injEq] at step
    obtain ⟨u,hu,v,hv,rfl,rfl⟩ := step
    exact ⟨rfl, by simp [value,hu,hv]⟩
  | load d s i =>
    have other := (Bounds.write_slot_effect (dst := d) rfl step).1
    simp only [changeOp]
    split
    · rename_i admitted
      obtain ⟨hok,ne⟩ := Bool.and_eq_true_iff.mp admitted
      subst ok
      have notUsed : (Term.word i).uses d = false ∧ (Term.size s).uses d = false := by simpa using ne
      refine ⟨other, ?_⟩
      rw [value_other other notUsed.1, value_other other notUsed.2]
      exact value_of_bound (Bounds.load_success_bound step)
    · exact other
  | store s i a =>
    cases ok with
    | true => exact ⟨store_terms step, value_of_bound (Bounds.store_success_next_bound step)⟩
    | false => exact store_others step
  | copy => exact copy_others step
  | move | cleanup | save | restore | views => trivial

def change : Bounds.Effect → Change
  | .unchanged => .keep
  | .system op ok => changeOp ok op
  | .frame writes _ => .frame writes
  | .unknown => .forgetAll

theorem change_sound {e : Bounds.Effect} (step : e.permits x y) : (change e).permits x y := by
  cases e with
  | unchanged => exact step
  | system op ok => obtain ⟨env,ran⟩ := step; exact changeOp_sound ran
  | frame writes _ => exact step.1
  | unknown => trivial

end Vive.Analysis.Cursor
