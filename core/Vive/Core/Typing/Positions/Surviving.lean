-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Positions.Reachable
import Vive.Core.Typing.Monotone

/-! The empty set of possible lenders allows inference over an
    arbitrary frame. At each reachable checked instruction, every
    reader in the incoming and retired frames has a possible parent. -/
namespace Vive.Core.Typing

variable {f a b : Frame} {g : Env} {i : Nat} {op : Op}

def Sourced (f : Frame) := ∀ i : Nat, f[i]? ≠ some .unresolved

theorem Sourced.parents (h : Sourced f) (hit : f[i]? = some s) (r : reader s) : ∃ j, j ∈ s.parents :=
  States.reader_parent r (fun eq => h i (eq ▸ hit))

theorem Sourced.entry (g : Env) : Sourced (Typing.entry g) := by
  intro i no
  obtain ⟨hi,_⟩ := Array.getElem?_eq_some_iff.mp no
  have lim : i < g.slots.size := by simpa [Typing.entry] using hi
  rw [at_entry lim] at no
  split at no <;> try contradiction
  cases h : g.roots i <;> simp [h] at no

theorem Sourced.weaken (h : Sourced a) (fit : Fits g a b) : Sourced b := by
  intro i eq
  have hold := fit.get i
  simp only [eq,Option.getD_some] at hold
  have lost : (a[i]?.getD .vacant) = .unresolved := by
    have nil := States.empty hold rfl
    rcases hold with same | ⟨_,bad,_⟩ | ⟨read,_,_,sub⟩
    · exact same
    · contradiction
    exact States.lost read nil
  cases src : a[i]? <;> rw [src] at lost
  · contradiction
  exact h i (src.trans (congrArg some lost))

theorem Retirable.relocatable (r : Retirable g f op) : WindowOrigins.Relocatable g.slots (scheduled op) f (endingSlots op) (returnedWindows g) := by
  rcases r with nil | valid
  · intro i _ active
    simp [WindowOrigins.active,List.isEmpty_iff.mp nil] at active
  exact valid.1

theorem Retirable.productive (r : Retirable g f op) : WindowOrigins.Productive f (endingSlots op) (returnedWindows g) :=
  r.relocatable.productive

open WindowOrigins in
private theorem retained_lender (ok : retained? name origin f ends windows = none)
    (w : i ∈ windows) (kept : i ∉ ends) (read : f[i]!.isRead)
    (src : origin i = some declared) (anchor : name j ∈ declared.roots) :
    j ∉ ends := by
  intro gone
  have named : (lenders origin windows).contains (name j) := by
    simp only [lenders,Std.HashSet.contains_ofList,List.contains_iff_mem,List.mem_flatMap]
    exact ⟨i,w,by simpa [src] using anchor⟩
  have a : ends.any (fun j => (lenders origin windows).contains (name j)) :=
    List.any_eq_true.mpr ⟨j,gone,named⟩
  have b : windows.isEmpty = false := List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem w)
  simp only [retained?,a,b,Bool.not_true,Bool.or_self,Bool.false_eq_true,if_false,Id.run] at ok
  have miss := List.find?_eq_none.mp ok i w
  simp [read,kept,src,endingNames,Thunk.get,Std.HashSet.contains_ofList] at miss
  exact miss _ anchor _ gone rfl

/-- A named lender cannot expire while its window remains a reader. -/
theorem Retirable.lender (r : Retirable g f op) (w : i ∈ returnedWindows g)
    (kept : i ∉ endingSlots op) (read : (retire g f op)[i]!.isRead)
    (src : (g.slot i).origins = some declared)
    (anchor : (ValueInputs.workingNames g.caller)[j]! ∈ declared.roots) :
    j ∉ endingSlots op := by
  rcases r with nil | valid
  · simp [List.isEmpty_iff.mp nil]
  exact retained_lender valid.2 w kept read src anchor

/-- At a checked release, a rebased loan names precisely the
    surviving endpoints reachable through expiring descriptors. -/
theorem Retirable.survivors (r : Retirable g f op) (member : i ∈ returnedWindows g)
    (active : WindowOrigins.active f (endingSlots op) i) :
    (promote f (endingSlots op) i).parents ≠ [] ∧
    ∀ j, j ∈ (promote f (endingSlots op) i).parents ↔ WindowOrigins.Endpoint f (endingSlots op) i j := by
  rw [(promoted active).2]
  exact ⟨r.productive _ member active,fun _ => WindowOrigins.source_iff⟩

theorem Sourced.retire (h : Sourced f) (r : Retirable g f op) : Sourced (Typing.retire g f op) := by
  intro i bad
  rcases retire_at g f op i with same | ⟨mem,eq⟩
  · exact h i (same.symm.trans bad)
  have lost := Option.some.inj (eq.symm.trans bad)
  unfold promote WindowOrigins.update at lost
  split at lost
  · rename_i active
    have found := r.productive _ mem active
    cases hit : WindowOrigins.sources f (endingSlots op) i with
    | nil => exact found hit
    | cons x xs => rw [hit] at lost; contradiction
  cases slot : f[i]? <;> rw [slot] at lost
  · contradiction
  exact h i (slot.trans (congrArg some lost))

private theorem wrote (g : Env) (op : Op) (i : Nat) : writeState g op i ≠ .unresolved := by
  have home : (g.roots i).elim .live .loan ≠ SlotState.unresolved := by cases g.roots i <;> simp
  have rooted (src) : issued g i src ≠ SlotState.unresolved := by unfold issued; split <;> simp
  unfold writeState
  simp only [Id.run,pure,bind]
  repeat' first | exact home | apply rooted | split
  all_goals simp

private theorem capture_source (g : Env) (d : Proc) : capture g d args i slot ok ≠ some .unresolved := by
  unfold capture issued
  repeat' first | split | simp

theorem Sourced.result (h : Sourced f) : Sourced (Typing.result g f op ok) := by
  intro i failure
  rcases result_at g f op ok i with same | ⟨v,here,assigned⟩
  · exact h i (same.symm.trans failure)
  have eq := Option.some.inj (here.symm.trans failure)
  cases assigned with
  | called _ cap => exact capture_source _ _ (eq ▸ cap)
  | cleanup | clear => contradiction
  | write _ => exact wrote _ _ _ eq
  | take _ => unfold takeState at eq; split at eq <;> contradiction

theorem WellTyped.retirable (ok : WellTyped p root notes) (seen : Reached p root notes q pc)
    (read : q.code[pc]? = some (.step op y z)) :
    Retirable (env p q.decl notes.plan) ((notes.point q.decl.name pc).getD default).frame op := by
  obtain ⟨_,_,_,pt,point,_,_,fetch,_,valid,_⟩ := reachable_typed ok seen
  cases Option.some.inj (fetch.symm.trans read)
  simp only [point,Option.getD_some]
  cases valid
  assumption

theorem WellTyped.sourced (typed : WellTyped p root notes) (path : Reached p root notes q pc) :
    Sourced ((notes.point q.decl.name pc).getD default).frame :=
  typed.invariant (contract:=fun _ f => Sourced f) (fun _ _ => Sourced.entry _) (fun _ _ _ _ h fit => h.weaken fit)
    (fun _ _ _ _ _ seen read h _ => (h.retire (typed.retirable seen read)).result) path

end Vive.Core.Typing

