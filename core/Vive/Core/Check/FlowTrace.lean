-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Walk
import Vive.Core.Check.JoinProof
import Vive.Core.Check.Width
import Vive.Core.Result

/-! Exact worklist obligations sent by a successful operation. The
    receiver sees the promoted state, while the input at the join
    remains stored before promotion. -/
namespace Vive.Core.Check.Flow

theorem located {d : Proc} {r : Result α} (h : d.atInstruction pc r = .ok x) : r = .ok x := by
  unfold Proc.atInstruction at h
  cases r <;> simp_all [Except.mapError]

theorem entered (ok : enter c pc old incoming = .ok (some joined)) :
    (old = none ∧ joined = incoming) ∨
    ∃ s, old = some s ∧ joinLive c.slots s incoming.live = .ok (some joined.live) := by
  cases old with
  | none =>
    left
    simp [enter,pure,Except.pure] at ok
    exact ⟨rfl,ok.symm⟩
  | some old =>
    right
    unfold enter at ok
    obtain ⟨mid,merge,out⟩ := Result.bind_ok ok
    cases mid with
    | none => simp_all [enter,pure,Except.pure]
    | some next =>
      have eq := Option.some.inj (Except.ok.inj out)
      subst joined
      exact ⟨old,rfl,located merge⟩

theorem skipped (ok : enter c pc old incoming = .ok none) :
    ∃ s, old = some s ∧ joinLive c.slots s incoming.live = .ok none := by
  cases old with
  | none => simp_all [enter,pure,Except.pure]
  | some old =>
    unfold enter at ok
    obtain ⟨mid,merge,out⟩ := Result.bind_ok ok
    cases mid with
    | none => exact ⟨old,rfl,located merge⟩
    | some _ => simp_all [pure,Except.pure]

def branches (c : Config) (pc : Nat) (input : Payload) (op : Op)
    (yes no : Nat) (a b : Live) : List Edge :=
  let success := (yes, child c input op a)
  if c.possible pc op then [(no, child c input op b),success] else [success]

inductive Sent (c : Config) (pc : Nat) (input : Payload) : Instr → List Edge → Prop where
  | finish (accepted : checkReturn c.scope.decl input.live ok c.scope.program.records = .ok ()) : Sent c pc input (.ret ok) []
  | fault : Sent c pc input .fault []
  | jump : Sent c pc input (.jump j) [(j,input)]
  | step (out : outcomes c pc input.live input.loans op = .ok (a,b)) :
      Sent c pc input (.step op yes no) (branches c pc input op yes no a b)

/-- Every successful emission prepends exactly the selected children.
    The existing tail stays in order. A dynamic split visits the
    refusal arm before the success arm even when the targets coincide. -/
theorem emitted (ok : emit c pc input rest = .ok more) :
    ∃ additions, Sent c pc input c.code[pc]! additions ∧ more = additions ++ rest := by
  unfold emit at ok
  rw [c.returnPlan_eq] at ok
  split at ok
  · rename_i arm eq
    rw [eq]
    obtain ⟨v,checked,out⟩ := Result.bind_ok ok
    cases v
    exact ⟨_,.finish (located checked),(Except.ok.inj out).symm⟩
  · rename_i eq
    rw [eq]
    exact ⟨_,.fault,(Except.ok.inj ok).symm⟩
  · rename_i dst eq
    rw [eq]
    exact ⟨_,.jump,(Except.ok.inj ok).symm⟩
  · rename_i op y n eq
    rw [eq]
    obtain ⟨⟨a,b⟩,sent,pending⟩ := Result.bind_ok ok
    refine ⟨_,.step sent,?_⟩
    by_cases possible : c.possible pc op
    · simp only [branches,possible,if_true] at pending ⊢
      split at pending <;> split at pending <;>
        obtain ⟨_,_,returned⟩ := Result.bind_ok pending <;>
        exact (Except.ok.inj returned).symm
    · simpa [branches,possible,pure,Except.pure,bind,Except.bind] using pending.symm

private theorem refusal (d : Proc) (op : Op) : d.mayRefuse quiet pc op → op.canTakeFailure := by
  unfold Proc.mayRefuse
  split <;> intro h <;> first | exact h | rfl

/-- The vacancy analysis only removes ordinary refusal edges. -/
theorem setup_possible (h : (setup p d code slots quiet plan detail).possible pc op) : op.canTakeFailure :=
  refusal d op (Bool.and_eq_true_iff.mp h).1

/-- Feasible targets in the order used by the reader. -/
def enabled (c : Config) (pc : Nat) : Instr → List Nat
  | .jump dst => [dst]
  | .step op yes no => if c.possible pc op then [no,yes] else [yes]
  | _ => []

theorem Sent.enabled (sent : Sent c pc input ins additions) :
    additions.map Prod.fst = Flow.enabled c pc ins := by
  cases sent with
  | finish | fault | jump => rfl
  | @step op _ _ _ _ _ => by_cases allowed : c.possible pc op <;> simp [Flow.enabled,branches,allowed]

theorem enabled_targets (c : Config) (pc : Nat) (ins : Instr)
    (safe : ∀ op, c.possible pc op → op.canTakeFailure) :
    (enabled c pc ins).Sublist ins.successors.reverse := by
  cases ins with
  | ret | fault | jump => simp [enabled,Instr.successors,Instr.edges]
  | step op y n =>
    by_cases allowed : c.possible pc op
    · simp [enabled,Instr.successors,Instr.edges,allowed,safe op allowed]
    by_cases can : op.canTakeFailure <;> simp [enabled,Instr.successors,Instr.edges,allowed,can]

theorem Sent.targets (sent : Sent c pc input ins additions)
    (safe : ∀ op, c.possible pc op → op.canTakeFailure) :
    (additions.map Prod.fst).Sublist ins.successors.reverse := by
  rw [sent.enabled]
  exact enabled_targets c pc ins safe

/-- The outgoing refusal combines the callee's reported state
    with the preflight state when the call lends a window. -/
def Refusal (slots : Array Slot) (op : Op) (initial ordinary output : Live) : Prop :=
  match op with
  | .call _ _ _ (_ :: _) => ∃ merged, joinLive slots initial ordinary = .ok merged ∧ output = merged.getD initial
  | _ => output = ordinary

/-- Recover the exact ordinary transfer from the admission reader.
    The success state is used directly. -/
theorem transferred (ok : outcomes c pc state loans op = .ok (yes,no)) :
    ∃ ordinary,
      transfer c.scope pc (if c.loanStates then loans.roots.contains else fun _ => false) state op =
        .ok (yes,ordinary) ∧ Refusal c.slots op state ordinary no := by
  unfold outcomes at ok
  obtain ⟨_,_,next⟩ := Result.bind_ok ok
  obtain ⟨⟨a,b⟩,trans,rest⟩ := Result.bind_ok next
  have applied := located trans
  dsimp only at rest
  split at rest
  · obtain ⟨joined,hit,returned⟩ := Result.bind_ok rest
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj returned)
    have join := located hit
    cases merged : joinLive c.slots state b <;> simp [merged,Except.mapError] at join
    subst joined
    exact ⟨b,applied,_,merged,rfl⟩
  · rename_i excluded
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj rest)
    refine ⟨b,applied,?_⟩
    unfold Refusal
    split
    · exact (excluded _ _ _ _ _ rfl).elim
    · rfl

theorem outcomes_width (width : state.size = c.slots.size) (ok : outcomes c pc state loans op = .ok (yes,no)) :
    yes.size = c.slots.size ∧ no.size = c.slots.size := by
  obtain ⟨ordinary,local_,refusal⟩ := transferred ok
  obtain ⟨success,failed⟩ := transfer_width local_
  refine ⟨success.trans width,?_⟩
  unfold Refusal at refusal
  split at refusal
  · obtain ⟨merged,joined,rfl⟩ := refusal
    cases merged with
    | none => exact width
    | some s => exact (joinLive_strict width joined).1
  · rw [refusal,failed,width]

theorem Sent.width (sent : Sent c pc input ins additions) (width : input.live.size = c.slots.size) :
    ∀ x ∈ additions, x.2.live.size = c.slots.size := by
  cases sent with
  | finish | fault => simp
  | jump => simpa
  | @step op a b yes no h =>
    obtain ⟨left,right⟩ := outcomes_width width h
    by_cases possible : c.possible pc op <;> simp [branches,child,possible,left,right]

private theorem length_map {xs : List α} {f : α → Result β} (ok : xs.mapM f = .ok ys) :
    ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases ok; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨_,_,rest⟩ := Result.bind_ok ok
    obtain ⟨_,tail,eq⟩ := Result.bind_ok rest
    cases Except.ok.inj eq
    simp [ih tail]

theorem entry_width (d : Proc) (ok : d.slots.toArray.mapM (entrySlot d) = .ok live) :
    live.size = d.slots.length := by
  rw [Array.mapM_eq_mapM_toList,List.toList_toArray] at ok
  cases h : d.slots.mapM (entrySlot d) with
  | error _ => rw [h] at ok; cases ok
  | ok xs =>
    rw [h] at ok
    cases Except.ok.inj ok
    simpa using length_map h

end Vive.Core.Check.Flow
