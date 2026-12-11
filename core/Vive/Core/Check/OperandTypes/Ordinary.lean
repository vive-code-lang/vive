-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.OperandTypes.Deferred
import Vive.Core.Check.OperandTypes.Storage
import Vive.Core.Check.OperandTypes.Places
import Vive.Core.Check.OperandTypes.Aggregates
import Vive.Core.Check.OperandTypes.Host
import Vive.Core.Check.OperandTypes.Objects
import Vive.Core.Check.Resolve.Opcode
import Vive.Core.Typing.Traversal

/-! Every ordinary opcode either issues correctly typed operand roles
    or identifies local loan numbers whose types follow from the first
    successful inspection in the source worklist. -/
namespace Vive.Core.Check.OperandScope
open Result

private theorem Matched.visible (m : Matched d g) : Ensures (fun i => i < g.slots.size ∧ g.ty i = t ∧ (d.slot i).name = n)
    (d.typed n t) := by
  unfold Ensures
  intro i hit
  exact ⟨(m.typed hit).1,(m.typed hit).2,(m.index (typed_index hit)).2⟩

theorem Matched.refElem (m : Matched d g) : Ensures (fun t => g.ty i = .ref t) (Check.refElem d i) := by
  simp only [Check.refElem,m.ty]
  split <;> first | exact ensures_throw _ | apply (ensures_pure _).mpr; assumption

private theorem Matched.prefixCell (m : Matched d g) :
    Ensures (fun (i,n,t) => i < g.slots.size ∧ g.ty i = .arrayPrefix n t) (Check.prefixCell d name) := by
  unfold Check.prefixCell
  apply through m.checkedIndex
  rintro i ⟨hi,_⟩
  simp only [m.ty]
  split <;> first | exact ensures_throw _ | exact (ensures_pure _).mpr ⟨hi,by assumption⟩

private theorem Matched.compactElem (m : Matched d g) : Ensures (fun t => g.ty i = .compact t) (Check.compactElem d i) := by
  simp only [Check.compactElem,m.ty]
  split <;> first | exact ensures_throw _ | apply (ensures_pure _).mpr; assumption

private theorem Matched.ending (m : Matched d g) {names : List String} :
    Ensures (Resolved g) (do return .endLoans (← names.mapM d.index)) := by
  apply ensures_bind.mpr
  intro ids hit
  apply (ensures_pure _).mpr
  apply Or.inr
  intro i hi
  obtain ⟨_,_,h⟩ := mapM_produced hit hi
  exact m.bound h

private theorem writable {ty : Ty} (h : ty = Ty.bytesOf true ty.packedFormat?) :
    ty.byteCarrier = .mutbytes := by
  rw [h]
  cases ty.packedFormat? <;> rfl

private theorem Matched.table (m : Matched d g) {names : List String} {rows : List Nat}
    (out : Typed g dst (.slice .bytes)) (anchor : Typed g home .word)
    (read : names.mapM (d.typed · .bytes) = .ok rows) : Typing.HasOperands g (.host (.table dst home rows)) := by
  have items : ∀ i ∈ rows, Typed g i .bytes := by
    intro i hit
    obtain ⟨_,_,cell⟩ := mapM_produced read hit
    exact m.typed cell
  refine ⟨⟨out.2,anchor.2,fun i h => (items i h).2⟩,?_⟩
  simp [Typing.Traversal.operands_eq,Operation.traverse,StateT.run_bind,StateT.run_pure,Typing.Traversal.recordSlot_run,
    Typing.Traversal.slots_run,List.forall_mem_append,out.1,anchor.1]
  rintro role i (⟨hit,_⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩)
  · exact (items i hit).1
  · exact anchor.1
  · exact out.1

private theorem fromWords : Typing.operands (.fromWords i args) = ([(.write,i)],args.reverse.flatMap Typing.Traversal.registers) := by
  simp [Typing.Traversal.operands_eq,Operation.traverse,StateT.run_bind,StateT.run_pure,Typing.Traversal.recordSlot_run,Typing.Traversal.args_run]

private theorem Matched.ownerWords (m : Matched d g) {names : List String} :
    Ensures (Resolved g) (do return .fromWords (← d.typed name .owner) (← names.mapM d.word)) := by
  apply through m.checkedTyped
  rintro i ⟨hi,ty⟩
  apply ensures_bind.mpr
  intro args hit
  apply (ensures_pure _).mpr
  apply Or.inl
  refine ⟨ty,?_⟩
  rw [fromWords]
  refine ⟨by simpa using hi,?_⟩
  intro k mem
  obtain ⟨a,inside,cell⟩ := List.mem_flatMap.mp mem
  cases a <;> try contradiction
  cases List.mem_singleton.mp cell
  obtain ⟨_,_,h⟩ := mapM_produced hit (List.mem_reverse.mp inside)
  exact ⟨(m.word h).1,.inr (m.word h).2⟩

private theorem checkRead {g : Typing.Env} (hi : i < g.slots.size) (hj : j < g.slots.size) (dest : g.ty i = t) (read : g.project j q = some t) :
    Typing.HasOperands g (Op.readPlace i j t q) :=
  readPlace ⟨hi,dest⟩ hj read

private theorem droppable {g : Typing.Env}
    (ok : ¬((g.ty i).isBorrowed && i < g.caller.args.length && (g.slot i).origins.isNone)) :
    Typing.Shape g (.drop i) := by
  intro yes
  simp [yes] at ok
  by_cases h : g.caller.args.length ≤ i
  · exact .inl h
  exact .inr (Option.isSome_iff_ne_none.mpr (ok (Nat.lt_of_not_ge h)))

private theorem opensSlice (src : (g.ty j).sliceElement? = some elem) (dst : g.ty i = .slice elem) :
    Typing.Shape g (.openSlice i j a b) := by
  simp only [Typing.Shape,dst]
  unfold Ty.sliceElement? at src
  split at src <;> cases src <;> simp_all <;> exact ⟨rfl,rfl⟩

private theorem opens (lookup : SameLookup rs g.records) (dst : g.ty i = t)
    (target : t.isWindow) (window : (g.ty j).isWindow)
    (permit : ¬(t.isExclusiveView && !(g.ty j).isExclusiveView))
    (build : ObjectShape.opening rs (g.ty j) t = .ok opening) :
    Typing.Shape g (.object (.view i j a b opening)) := by
  simp only [Typing.Shape,Typing.Object,dst]
  refine ⟨target,window,?_,?_⟩
  · intro exclusive
    simpa [exclusive] using permit
  have same : ObjectShape.opening rs (g.ty j) t = ObjectShape.opening g.records (g.ty j) t := by
    simp only [ObjectShape.opening,ObjectShape.layoutOf,ObjectShape.byteLayoutOf,ObjectShape.ofType_lookup lookup]
  rw [←same,build]
  rfl

macro "operandsOf" m:ident lookup:ident origin:ident : tactic => `(tactic| (
  try simp only [bind_assoc,pure_bind]
  repeat' readStep
    (OperandScope.index => apply through (Matched.checkedIndex $m); rintro _ ⟨_,_⟩)
    (OperandScope.typed => apply through (Matched.visible $m); rintro _ ⟨_,_,_⟩)
    (OperandScope.loan => apply through (Matched.checkedLoan $m); rintro _ ⟨_,_⟩)
    (OperandScope.ref => apply through (Matched.checkedRef $m); rintro _ ⟨_,_⟩)
    (OperandScope.word => apply through (Matched.checkedWord $m); intro _ _)
    (expectTy => apply through (Matched.checksType $m); intro _ _)
    (Check.bufferSlot => apply through (Matched.bufferSlot $m); rintro _ ⟨_,_,_⟩)
    (Check.bufferElem => apply through (Matched.bufferElem $m); intro _ _)
    (Check.refElem => apply through (Matched.refElem $m); intro _ _)
    (Check.prefixCell => apply through (Matched.prefixCell $m); rintro ⟨_,_,_⟩ ⟨_,_⟩)
    (Check.compactElem => apply through (Matched.compactElem $m); intro _ _)
    (HostView.slice => apply through (Matched.hostSlice $m); rintro ⟨_,_⟩ ⟨_,_⟩)
    (FieldProjection.field => apply through (field $lookup $origin); rintro ⟨_,_⟩ _)
    (FieldProjection.resolve => apply through (Matched.route $m $lookup $origin); rintro ⟨_,_⟩ h; specialize h (by assumption))
  all_goals try contradiction
  all_goals try simp only [Matched.ty $m,Matched.origins $m,Matched.args $m] at *
  all_goals apply Or.inl
  all_goals try split
))
theorem Matched.keyOrWord (m : Matched d g) (tickets : RootNames d g) (origin : d.decl.layoutSite = g.caller.layoutSite)
    (lookup : SameLookup p.records g.records) :
    Ensures (Resolved g) (resolveKeyOrWordOp p d words) := by
  opcodeCases resolveKeyOrWordOp
  case fallback => exact present (m.wordOp tickets origin lookup)
  all_goals operandsOf m lookup origin
  all_goals apply operands
  all_goals try simp_all [Typing.Shape,Typing.Scalar]
  all_goals repeat' first | assumption | rfl | constructor

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem Matched.ordinary (m : Matched d g) (tickets : RootNames d g) (origin : d.decl.layoutSite = g.caller.layoutSite)
    (lookup : SameLookup p.records g.records) :
    Ensures (Resolved g) (resolveOrdinaryOp p d words) := by
  sectionCases resolveOrdinaryOp using m.keyOrWord tickets origin lookup
  case pack | unpack =>
    unfold Ensures; exact fun _ hit => .inl (m.product lookup origin hit)
  case inject | «case» =>
    unfold Ensures; exact fun _ hit => .inl (m.variant lookup origin hit)
  case slice_table =>
    operandsOf m lookup origin
    exact m.table ⟨by assumption,by assumption⟩ ⟨by assumption,by assumption⟩ (by assumption)
  case owner_from => exact m.ownerWords
  case end_loans => exact m.ending
  case view_open | view_int_bytes | slice_open =>
    try unfold Check.openView
    operandsOf m lookup origin
    all_goals apply operands
    all_goals first
      | (apply opensSlice <;> assumption)
      | (apply opens lookup <;> first | assumption | simp_all)
      | repeat' first | assumption | constructor
  case field => exact through (m.hostField lookup) fun op ok => (ensures_pure _).mpr (.inl ok)
  case dup | borrow_place | read_place | ref_local | ref_field | ref_u8 | ref_word =>
    operandsOf m lookup origin
    all_goals first
      | (apply property <;> assumption)
      | (apply operands; exact ⟨by assumption, by rw [Typing.Env.record, ← lookup, ← show d.decl.origin = g.caller.origin from congrArg LayoutSite.file origin]; assumption⟩)
      | apply checkRead
      | (apply operands; apply access)
      | (apply operands; assumption)
    all_goals try assumption
    all_goals try rfl
    all_goals try (apply dereference <;> assumption)
    all_goals try (apply direct; assumption)
    all_goals try (apply member <;> assumption)
    all_goals try (apply duplicate <;> first | assumption | simp_all)
    all_goals repeat' first | assumption | rfl | constructor
  case bytes_len | array_len | drop =>
    operandsOf m lookup origin
    all_goals apply operands
    all_goals first
      | (apply widthOfBytes <;> assumption)
      | (apply widthOfArray <;> assumption)
      | (apply droppable; assumption)
      | repeat' first | assumption | constructor
  all_goals operandsOf m lookup origin
  all_goals apply operands
  all_goals try simp_all [Typing.Shape,Typing.Object,Typing.Host,Typing.Scalar,Ty.isExclusiveView,Ty.isBorrowed,
    show (Ty.slice .word).isIntegerSlice = true from rfl]
  all_goals repeat' first | assumption | rfl | constructor
  all_goals first
    | exact ObjectShape.selected lookup (by assumption)
    | (rw [← ObjectShape.elementLoan_lookup lookup]; assumption)
    | exact ObjectShape.described lookup (by assumption)
    | (apply writable; assumption)
    | (intro eq; simp_all)

end Vive.Core.Check.OperandScope
