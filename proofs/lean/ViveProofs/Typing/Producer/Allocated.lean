-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Products.Transfer
import ViveProofs.Typing.Producer.CallReads

/-! Transfer the operand evidence at a resolved source instruction
    to the allocated instruction. The source checks continue to cover
    writes, updates, consuming reads, loan sources and call actuals.
    A coalesced value read requires a live definition at its new home. -/
namespace ViveProofs.Typing.Producer
open Vive.Core Vive.Core.Typing
open Check.Flow.AccessFacts

theorem Issued.projection (made : Issued q c t) (keep : SSA.allows q.graph pc a b)
    (hit : q.code[pc]? = some (.step op y n)) :
    ∃ (raw : Op) (r : ReadMap), c.code[pc]? = some (.step raw y n) ∧
      SSA.Lands a r.slot ∧ SSA.Lands b r.word ∧ r.operation raw = op := by
  obtain ⟨f,at_⟩ := made.graph pc
  obtain ⟨ins,fetch,ins_⟩ := Option.map_eq_some'.mp (at_.symm.trans hit)
  cases ins <;> try contradiction
  obtain ⟨_,rfl,rfl⟩ := IR.Instruction.step.inj ins_
  obtain ⟨r,slots,words,eq⟩ := made.encoded.projection keep fetch
  exact ⟨_,r,fetch,slots,words,(IR.Instruction.step.inj (Option.some.inj (eq.symm.trans hit))).1⟩

namespace Allocated

def popped : Op → Option Nat
  | .object (.popPrefix _ i) | .take _ i | .stake _ _ i | .compactNext _ i | .compactNextBack _ i => some i
  | _ => none

def mutable : Op → Option Nat
  | .reverseRange i .. => some i
  | op => popped op

/-- Renaming a read keeps the checker’s classification of the instruction,
    including the slots involved in mutation, guarding and loan creation. -/
structure Preserved (op mapped : Op) : Prop where
  popped : popped mapped = popped op
  mutable : mutable mapped = mutable op
  restores : restoresOctets mapped = restoresOctets op
  standard : standard mapped = standard op
  grouped : grouped mapped = grouped op
  guarded {ty} : Check.Flow.AccessFacts.guard ty mapped = Check.Flow.AccessFacts.guard ty op
  roots {g i} : writeRoots g mapped i = writeRoots g op i
  partition {g} : partitioned g mapped = partitioned g op

theorem preserved (r : ReadMap) (op : Op) : Preserved op (r.operation op) := by
  cases op
  case' destination o | object o | host o | protocol o | bank o | caseOf _ _ _ o => cases o
  case' host.table => rw [Allocation.table_eq]
  all_goals constructor <;> intros <;> try rfl
  all_goals
    simp [ReadMap.operation, Operation.mapOperands, Operation.traverse, Id.run, List.mapM_id,
      show r.operand .take = id from rfl, show r.operand .write = id from rfl, partitioned]

theorem popped_eq (r : ReadMap) (op : Op) : popped (r.operation op) = popped op :=
  (preserved r op).popped

theorem mutable_eq (r : ReadMap) (op : Op) : mutable (r.operation op) = mutable op :=
  (preserved r op).mutable

theorem restore (op : Op) (r : ReadMap) : restoresOctets (r.operation op) = restoresOctets op :=
  (preserved r op).restores

theorem standard_eq (op : Op) (r : ReadMap) : standard (r.operation op) = standard op :=
  (preserved r op).standard

/-- A range mutation that uses the disjoint-child permission retains
    the exact pair of bound slots selected by the source. -/
def Coordinates (c : Check.TransferScope) (g : Env) (op : Op) (r : ReadMap) :=
  ∀ i first count k, op = .reverseRange i first count → ChildLoans.window? c.decl i first count = some k →
    ∃ last, i = 0 ∧ first = .reg k ∧ count = .reg last ∧ r.operation op = op ∧
      ChildLoans.window? g.caller i first count = some k

private theorem child_pair (used : ChildLoans.window? caller i first count = some k) :
    ∃ last, i = 0 ∧ first = .reg k ∧ count = .reg last ∧ caller.childWindows ≠ [] := by
  by_cases root : i = 0
  case neg => simp [ChildLoans.window?,root,_root_.guard,failure,Bind.bind,Option.bind] at used
  cases first <;> cases count <;> simp [ChildLoans.window?,_root_.guard,failure,Bind.bind,Option.bind,root] at used
  rename_i a b
  split at used <;> try contradiction
  cases Option.some.inj used
  exact ⟨b,root,rfl,rfl,by intro eq; simp [eq] at *⟩

theorem coordinates {pc : Nat} (made : Issued q c t) (start : c.code[pc]? = some (.step raw y n))
    (end_ : q.code[pc]? = some (.step (r.operation raw) y n)) :
    Coordinates c.scope (env p q.decl plan) raw r := by
  rintro i first count k rfl used
  obtain ⟨last,rfl,rfl,rfl,children⟩ := child_pair used
  have retain := made.children (made.childWindows ▸ children) pc none k last y n start
  exact ⟨last,rfl,rfl,rfl,(IR.Instruction.step.inj (Option.some.inj (end_.symm.trans retain))).1,
    by simpa only [ChildLoans.window?,env,made.childWindows] using used⟩


def Ready (f : Frame) (map_ : Nat → Nat) := ∀ i, map_ i = i ∨ Present f (map_ i) true

theorem queries (h : Queries c f op) (r : ReadMap) (s : Ready f r.slot) (w : Ready f r.word) :
    Queries c f (r.operation op) := by
  unfold Queries ReadMap.operation at *
  rw [Operation.foldOperands_map]
  revert h
  apply Operation.foldOperands_rel op (fun (a b : Prop) => a → b)
  · exact id
  · intro role i x y holds ⟨valid,one⟩
    refine ⟨holds valid,?_⟩
    cases role <;> try exact one
    rcases s i with here | live_
    · simpa [ReadMap.operand,here] using one
    exact live_
  intro arg x y holds ⟨valid,one⟩
  refine ⟨holds valid,?_⟩
  cases arg
  · trivial
  rename_i i
  rcases w i with here | live_
  · simpa [ReadMap.argument,here] using one
  exact live_

theorem slots (op : Op) (r : ReadMap) :
    (operands (r.operation op)).1 = (operands op).1.map fun pair => (pair.1,r.operand pair.1 pair.2) := by
  unfold operands ReadMap.operation
  rw [Operation.foldOperands_map]
  apply Operation.foldOperands_rel op (fun (xs ys : List (IR.Role × Nat) × List Nat) =>
    xs.1 = ys.1.map fun pair => (pair.1,r.operand pair.1 pair.2))
  · rfl
  · intro role i a b eq
    simp only [List.map_cons,eq]
  intro a x y eq
  cases a <;> exact eq

theorem mapped (ok : Check.transfer c pc (SlotState.hasLoan f) f op = .ok out) (h : Queries c f op)
    (r : ReadMap) (s : Ready f r.slot) (w : Ready f r.word)
    (duty : Obligations g f (r.operation op)) (plain : restoresOctets op = false)
    (roots : Sources g f (r.operation op)) (reuse : Reuse c g) (width : f.size = g.slots.size)
    (ty : ∀ i, g.ty i = (c.slot i).ty) (types : HasOperands g (r.operation op))
    (guards : Guarded g (r.operation op)) (sep : Separates g f (r.operation op)) :
    Reads g f (r.operation op) := by
  refine (queries h r s w).reads duty ((restore op r).trans plain) roots reuse width ?_ types guards sep
  intro i need
  rw [(preserved r op).guarded] at need
  have free := guard_available (pc:=pc) (s:=f) c g ty need
  unfold Result.Ensures at free
  exact free _ ok

/-- The ticket in these instructions records the view's storage identity. -/
def ticket : Op → Bool
  | .destination (.fill ..) | .destination (.cancel ..) => true
  | _ => false

private theorem duty (one : simple op) (r : ReadMap) (home : ticket (r.operation op) → r.slot = id) :
    Obligations g f (r.operation op) = Obligations g f op := by
  cases op <;> first | rfl | (exact Bool.noConfusion one) | skip
  case destination o =>
    cases o <;> try rfl
    all_goals
      have slot := home rfl
      cases r
      cases slot
      rfl
  case object o | host o | protocol o | bank o => cases o <;> rfl

private theorem end_eq (r : ReadMap) (ids : List Nat) : r.operation (.endLoans ids) = .endLoans ids := by
  simp [ReadMap.operation,ReadMap.operand,Operation.mapOperands,Operation.traverse,Id.run,List.mapM_id]
  exact List.map_id _

theorem sources_map (r : ReadMap) (issued : Sources g f op) : Sources g f (r.operation op) := by
  intro ref mem write src get
  rw [slots] at mem
  obtain ⟨⟨role,i⟩,use_,rfl⟩ := List.mem_map.mp mem
  cases role <;> try contradiction
  rw [(preserved r op).roots] at get
  exact issued _ use_ rfl src get

def Backing (c : Check.TransferScope) (g : Env) (op : Op) :=
  Typing.Plain.Unbound g ∨ (Check.Flow.Parents c g ∧ Check.Flow.Creation.direct op ∧ Check.Flow.Creation.Backed g op)

theorem Backing.sources (h : Backing c g op) (r : ReadMap) (ok : Check.transfer c pc blocked f op = .ok out) :
    Sources g f (r.operation op) := by
  rcases h with plain | ⟨parents,mode,home⟩
  · exact .empty plain
  exact sources_map r (Check.Flow.Creation.sources parents mode home ok)

theorem Backing.duties (h : Backing c g op) (one : simple op) :
    Result.Ensures (fun _ => Obligations g f op) (Check.transfer c pc (SlotState.hasLoan f) f op) := by
  rcases h with plain | ⟨parents,_,home⟩
  · exact Check.Flow.AccessFacts.duties one plain
  exact Check.Flow.Creation.duties parents home one

theorem Backing.grouped (h : Backing c g op) (r : ReadMap) (one : grouped op) : Obligations g f (r.operation op) := by
  rcases h with plain | ⟨_,direct_,_⟩
  · exact grouped_duties plain ((preserved r op).grouped.trans one)
  unfold Check.Flow.AccessFacts.grouped at one
  split at one <;> first | contradiction | trivial

theorem primitive_reads (r : ReadMap) (one : standard op) (home : ticket (r.operation op) → r.slot = id)
    (s : Ready f r.slot) (w : Ready f r.word)
    (places : MatchesHomes c g) (roots : Backing c g op) (reuse : Reuse c g) (width : f.size = g.slots.size)
    (ty : ∀ i, g.ty i = (c.slot i).ty) (types : HasOperands g (r.operation op))
    (guards : Guarded g (r.operation op)) (apart : Separates g f (r.operation op))
    (ok : Check.transfer c pc (SlotState.hasLoan f) f op = .ok out) : Reads g f (r.operation op) := by
  have plain : restoresOctets op = false := by
    unfold restoresOctets
    split <;> first | contradiction | rfl
  have enough (queried : Queries c f op) (duties_ : Obligations g f (r.operation op)) :=
    mapped ok queried r s w duties_ plain (roots.sources r ok) reuse width ty types guards apart
  simp only [standard,Bool.or_eq_true] at one
  rcases one with (prim | group_) | end_
  · have checked := Check.Flow.AccessFacts.primitive (c:=c) (pc:=pc) (s:=f) prim
    have needed := roots.duties (pc:=pc) (f:=f) prim
    unfold Result.Ensures at checked needed
    apply enough (checked _ ok)
    rw [duty prim r home]
    exact needed _ ok
  · have needed := roots.grouped (f:=f) r group_
    by_cases part : Typing.partitioned g op
    · have same := Check.Flow.Product.locations r (Check.Flow.Product.of_partition part)
      have coverage := roots.sources r ok
      rw [same] at types guards apart needed coverage ⊢
      exact partitioned_reads places part reuse width types needed coverage guards apart ok
    exact enough (grouped_unpartitioned group_ (places.ordinary (Bool.eq_false_iff.mpr part)) ok) needed
  split at end_ <;> try contradiction
  rw [end_eq] at apart ⊢
  exact end_reads ok apart

theorem call_reads (links : Links p q c) (made : Issued q c t) (names : Names q.decl)
    (legal : Check.MergeableFrame (env p q.decl plan).slots f)
    (r : ReadMap) (s : Ready f r.slot) (w : Ready f r.word)
    (types : HasOperands (env p q.decl plan) (r.operation (.call n ts args ws)))
    (guards : Guarded (env p q.decl plan) (r.operation (.call n ts args ws)))
    (sep : Separates (env p q.decl plan) f (r.operation (.call n ts args ws)))
    (ok : Check.transfer c.scope pc (SlotState.hasLoan f) f (.call n ts args ws) = .ok out) :
    Reads (env p q.decl plan) f (r.operation (.call n ts args ws)) := by
  have roots : Sources (env p q.decl plan) f (r.operation (.call n ts args ws)) := by
    rw [Allocation.map_call]; exact .call
  refine mapped ok (Check.Flow.AccessFacts.call ok) r s w ?_ rfl roots (made.reuse legal) legal.1 made.ty types guards sep
  rw [Allocation.map_call] at types ⊢
  exact links.call_duties made names legal types ok

end Allocated
end ViveProofs.Typing.Producer
