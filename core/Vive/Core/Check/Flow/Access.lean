-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Effects
import Vive.Core.Check.Flow.AccessFacts
import Vive.Core.Typing.Delta.Plain

/-! Successful primitive operand queries imply the declarative access
    rules and the extra requirements on structural keys and tickets. -/
namespace Vive.Core.Check.Flow.AccessFacts
open Typing (Env Holds Available Access HasOperands Reads Obligations Separates From restoresOctets)
open Result

theorem holds_iff (inside : i < f.size) : Holds f i v ↔ Present f i v := by
  unfold Present Holds
  rw [getElem!_pos f i inside,getElem?_pos f i inside]
  cases v <;> cases f[i] <;> simp [Typing.Found,SlotState.present,Typing.occupied]

theorem Free.available (h : Free s i) : Available s i w := by
  intro a mem parent
  have all := Array.any_eq_false.mp h
  obtain ⟨j,hj,eq⟩ := Array.mem_iff_getElem.mp (show a ∈ s by simpa using mem)
  have no := all j hj
  rw [eq,(SlotState.mem_parents _).mp parent] at no
  contradiction

def Reuse (c : TransferScope) (g : Env) := ∀ i < g.slots.size, (c.slot i).canForget → Typing.forgettable (g.slot i)

private theorem ordinary (one : simple op) : restoresOctets op = false := by
  cases op
  case' object a => cases a
  all_goals first | rfl | contradiction

theorem Query.access (query : Query c s r i) (restore : restoresOctets op = false) (reuse : Reuse c g)
    (width : s.size = g.slots.size) (inside : i < g.slots.size) : Access g s op r i := by
  have holds : ∀ v, Present s i v → Holds s i v := fun _ h => (holds_iff (by omega)).mpr h
  cases r with
  | read | address => exact holds _ query
  | update => exact ⟨holds _ query.1,query.2.available⟩
  | take => exact ⟨holds _ query.1,.inr query.2.available⟩
  | clear => exact .inr ⟨reuse _ inside query.1,query.2.available⟩
  | actual => trivial
  | write =>
    dsimp only [Access]
    rw [if_neg (by simp [restore])]
    exact ⟨.inr query.1.available,.inl (query.2.imp (reuse _ inside) (holds false))⟩

private theorem ticket {u : Unit} {s : Live} {i : Nat} (h : ScopedRecords.checkSource s[i]! ref = .ok u) :
    s[i]? = some (.borrowed ref) := by
  have eq := ScopedRecords.checkSource_ok.mp h
  cases a : s[i]? <;> rw [getElem!_def,a] at eq
  · contradiction
  exact congrArg some eq

theorem duties_of_move (one : simple op)
    (move_ : ∀ a b, op = .move a b → Ensures (fun _ => Obligations g s op) (transfer c pc (SlotState.hasLoan s) s op)) :
    Ensures (fun _ => Obligations g s op) (transfer c pc (SlotState.hasLoan s) s op) := by
  cases op
  case' bank v | destination v | object v => cases v
  case' caseOf _ _ _ b => cases b
  all_goals try contradiction
  all_goals dsimp only [Obligations]
  all_goals try (unfold Ensures; exact fun _ _ => trivial)
  case move src dst => exact move_ _ _ rfl
  all_goals simp only [transfer,bind_assoc,ensures_bind,ensures_pure]
  all_goals intros
  all_goals repeat' first
    | exact ticket (by assumption)
    | exact (exclusive (by assumption)).2.available
    | apply And.intro

theorem duties (one : simple op) (roots : Typing.Plain.Unbound g) :
    Ensures (fun _ => Obligations g s op) (transfer c pc (SlotState.hasLoan s) s op) := by
  apply duties_of_move one
  rintro a b rfl
  unfold Ensures
  intro _ _ origin mem
  simp [roots b] at mem

def guard (ty : Nat → Ty) : Op → Option FrameLoan
  | .lendOctets dst src | .openWindow ⟨dst,src,_,_,_⟩ => if (ty dst).byteCarrier == .mutbytes then some (.exact src none) else none
  | .object (.reborrow dst src)
  | .object (.lend dst src ..) | .object (.view dst src ..) => if (ty dst).isExclusiveView then some (.exact src none) else none
  | .object (.project dst src _ pr) => if (ty dst).isExclusiveView then some (.exact src (some (.range pr.range))) else none
  | _ => none

def Guarded (g : Env) (op : Op) :=
  ∀ pair ∈ (Typing.operands op).1, (pair.1 matches .write) → (g.ty pair.2).isExclusiveView →
    ∀ src ∈ (Typing.writeRoots g op pair.2).toList, guard g.ty op = some src

instance : Decidable (Guarded g op) := by unfold Guarded; infer_instance

private theorem fieldAvailable (ok : requireField c pc (SlotState.hasLoan s) s i r = .ok u) :
    r.available s i := by
  by_cases active : SlotState.hasLoan s i
  · unfold requireField at ok
    split at ok <;> try contradiction
    rename_i allowed
    simpa [active] using allowed
  · apply FieldRange.available_iff.mpr
    intro state member parent
    have free : Free s i := Bool.eq_false_iff.mpr active
    have absent := free.available (w := none) state member parent
    simp [Typing.Found] at absent

theorem guard_available (scope : TransferScope) (g : Env) (ty : ∀ i, g.ty i = (scope.slot i).ty)
    (needed : guard g.ty op = some src) :
    Ensures (fun _ => Typing.CanBorrow s src) (transfer scope pc (SlotState.hasLoan s) s op) := by
  cases op
  case' object a => cases a
  case' openWindow w => obtain ⟨_,_,_,_,series⟩ := w; cases series
  all_goals try contradiction
  all_goals
    dsimp only [guard] at needed
    split at needed <;> try contradiction
    rename_i yes
    cases Option.some.inj needed
    rw [ty] at yes
    simp only [transfer,yes,if_true,bind_assoc,ensures_bind,ensures_pure]
    intros
    first | exact fieldAvailable (by assumption) | exact (available (by assumption)).available

def Sources (g : Env) (s : Live) (op : Op) :=
  ∀ ref ∈ (Typing.operands op).1, (ref.1 matches .write) →
    ∀ src ∈ (Typing.writeRoots g op ref.2).toList, From g s ref.2 src

theorem Sources.empty (roots : Typing.Plain.Unbound g) : Sources g s op := by
  intro ref _ _ src _
  simp [From,roots ref.2]

theorem Sources.call : Sources g s (.call n ts args ws) := by
  intro _ _ _ _ origin
  cases origin

theorem Queries.reads (queried : Queries c s op) (duty : Obligations g s op) (restore : restoresOctets op = false)
    (roots : Sources g s op) (reuse : Reuse c g) (width : s.size = g.slots.size)
    (source : ∀ src, guard g.ty op = some src → Typing.CanBorrow s src) (types : HasOperands g op) (results : Guarded g op) (apart : Separates g s op) :
    Reads g s op := by
  obtain ⟨words,queries⟩ := queried.operands
  refine ⟨fun i mem => (holds_iff (width ▸ (types.2.2 i mem).1)).mpr (words i mem),?_,apart,duty⟩
  intro ref mem
  refine ⟨(queries _ mem).access restore reuse width (types.2.1 _ mem),fun writing src get => ?_⟩
  refine ⟨roots ref mem writing src get,?_⟩
  intro exclusive
  exact source _ (results ref mem writing exclusive src get)

theorem checked_reads (h : transfer c pc (SlotState.hasLoan s) s op = .ok out)
    (queried : Queries c s op) (duty : Obligations g s op) (restore : restoresOctets op = false)
    (roots : Sources g s op) (reuse : Reuse c g) (width : s.size = g.slots.size)
    (ty : ∀ i, g.ty i = (c.slot i).ty) (types : HasOperands g op) (results : Guarded g op) (apart : Separates g s op) :
    Reads g s op := by
  refine queried.reads duty restore roots reuse width ?_ types results apart
  intro src needed
  have ok := guard_available (s:=s) (pc:=pc) c g ty needed
  unfold Ensures at ok
  exact ok _ h

theorem reads (h : transfer c pc (SlotState.hasLoan s) s op = .ok out) (one : simple op)
    (roots : Typing.Plain.Unbound g) (reuse : Reuse c g) (width : s.size = g.slots.size)
    (ty : ∀ i, g.ty i = (c.slot i).ty) (types : HasOperands g op) (guards : Guarded g op) (apart : Separates g s op) :
    Reads g s op := by
  have checked := primitive (c:=c) (pc:=pc) (s:=s) one
  have required := duties (c:=c) (pc:=pc) (s:=s) one roots
  unfold Ensures at checked required
  exact checked_reads h (checked _ h) (required _ h) (ordinary one) (.empty roots) reuse width ty types guards apart

end Vive.Core.Check.Flow.AccessFacts
