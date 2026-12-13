-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallEffects.Faults
import Vive.Core.CallEffects.Restrictions
import Vive.Core.Check.BankEffects
import Vive.Core.IR.SlotCounts
import Vive.Core.Requirements.Predicate
import Vive.Core.Requirements.Uses

namespace Vive.Core.Requirements

/-- A reachable use and the substitutions and unwind effects already resolved by Core. -/
structure Site where
  pc : Nat
  instruction : Instr
  transferred : Option (List Nat)
  bindings : Option (List (String × Ty)) := none
  conditional : Option (ProcInstance × List Nat) := none

private def keyInstruction : Op → Bool
  | .hash .. | .equal .. | .compareKeys .. | .hashRef .. | .relateRefs .. => true
  | _ => false

def select (procs : Std.HashMap String CheckedProc) (faults : CallRestrictions) : Instr → Nat → Option Site :=
  fun ins pc =>
    match ins with
    | .step (.call name types args _) .. =>
      let bindings := if types.isEmpty then some [] else procs[name]?.map (fun q => q.decl.params.zip types)
      let effect := faults.callEffect name types
      some ⟨pc, ins, if effect == .excluded then some args else none, bindings,
        if effect == .conditional then some (⟨name, types⟩, args) else none⟩
    | _ =>
      let transferred := ins.faultArgs []
      let relevant := match ins with
        | .step (.openScalar ..) .. => true
        | .step (.object (.view _ _ _ _ ⟨_, .toBytes⟩)) .. => true
        | .step op .. => (op matches .equalViews .. | .object (.fill ..) | .drop _ | .clear _ | .scalar _ (.copy _) | .scalar _ (.project ..)) ||
                           keyInstruction op || (bulkUses op).isSome
        | _ => false
      if relevant || transferred.isSome then some ⟨pc, ins, transferred, none, none⟩ else none

def Site.held (q : CheckedProc) (s : Site) (passed : List Nat) : List Ty :=
  (((q.unwindAt (s.pc))).filter (!passed.contains ·)).map (fun i => q.decl.slots[i]!.ty)

def Site.disposals (q : CheckedProc) (s : Site) : List Ty :=
  let ty := fun i => q.decl.slots[i]!.ty
  let direct := match s.instruction with | .step (.drop i) .. => [ty i] | _ => []
  match s.transferred with
  | none => direct
  | some passed => direct ++ s.held q passed

def Site.call (q : CheckedProc) (s : Site) : Option (String × Call) := do
  let .step (.call name _ ..) .. := s.instruction | none
  let bindings ← s.bindings
  guard (!bindings.isEmpty)
  return (name, ⟨q.decl.name, q.decl.body[s.pc]!.location, bindings⟩)

/-- A static method without a default needs a binding at an ordinary
    call site and at a foreign driver's callback. -/
@[inline] def bindingUse? (method? : String → Option ProcedureBindings)
    (location name : String) (types : List Ty) : Option Use :=
  if (method? name).any (!·.hasDefault) then some ⟨.binding ⟨name,types⟩, location, .call name, none⟩
  else none

private def Site.operation? (q : CheckedProc) (method? : String → Option ProcedureBindings) (s : Site) : Option Use := do
  let .step op .. := s.instruction | none
  let loc := q.decl.body[s.pc]!.location
  let ty := fun i => q.decl.slots[i]!.ty
  let referent := fun i => (ty i).referent
  let property := fun k t why => Use.mk (.property k t) loc (.direct why) none
  match op with
  | .scalar i (.project ..) | .scalar i (.copy _) => return property .duplicate (ty i) "dup"
  | .object (.fill _ i _) => return property .duplicate (ty i) "array.fill"
  | .object (.view _ src _ _ ⟨_, .toBytes⟩) =>
    let .view _ elem := ty src | none
    guard (!TypeGrowth.isGround elem)
    return ⟨.bytePlain elem, loc, .direct "view.open", none⟩
  | .clear i => return property .forget (ty i) "clear"
  | .hash _ i => return property .key (ty i) "value.hash"
  | .equal i _ => return property .key (ty i) "value.eq"
  | .compareKeys _ i _ => return property .key (ty i) "value.cmp"
  | .hashRef _ i => return property .key (referent i) "ref.hash"
  | .equalViews _ i _ =>
    let .slice t := ty i | none
    return property .integer t "slice.equal"
  | .relateRefs .equal _ i _ => return property .key (referent i) "ref.eq"
  | .relateRefs .compare _ i _ => return property .order (referent i) "ref.cmp"
  | .call name args .. => bindingUse? method? loc name args
  | _ => none

def Site.dispose (q : CheckedProc) (s : Site) (t : Ty) : Use :=
  ⟨.property .dispose t, q.decl.body[s.pc]!.location,
   if s.instruction matches .step (.drop _) .. then .direct "drop" else .direct "fault unwind", none⟩

def Site.guarded (q : CheckedProc) (s : Site) (app : ProcInstance) (t : Ty) : Use :=
  ⟨.disposeOnFault app t, q.decl.body[s.pc]!.location, .direct "fault unwind", none⟩

private def Site.sharedBanks (q : CheckedProc) (p : Checked) (s : Site) : List Use := Id.run do
  let .step (.call name types args _) .. := s.instruction | return []
  unless BankEffects.needsSelection p q.decl types && !args.Nodup do return []
  let slots := q.decl.slots.toArray
  return withRepeatedSlots 0 args fun repeated => args.zipIdx.filterMap fun (i,j) =>
    let slot := slots[i]!
    if slot.ty.isView && repeated i then
      some ⟨.sharedBank ⟨name,types⟩ j, q.decl.body[s.pc]!.location, .direct s!"repeated view slot '{slot.name}'", none⟩
    else none

private def Site.numericUses (q : CheckedProc) (s : Site) : List Use := Id.run do
  let .step (.openScalar dst operation args) .. := s.instruction | return []
  let line := q.decl.body[s.pc]!
  let target := q.decl.slots[dst]!.ty
  let source := q.decl.slots[(args.findSome? OpenArg.reg?).getD dst]!.ty
  let use := fun need => Use.mk need line.location (.direct line.words.head!) none
  match operation with
  | .floating fn =>
    let types := if fn == .bits then [source]
      else if fn.wordInput || target == source then [target] else [target,source]
    return types.map fun t => use (.property .floating t)
  | .integer fn =>
    let source := if fn.shifts then target else source
    let mut needs := [Predicate.property .integer source]
    if !fn.compares && target != source then needs := .property .integer target :: needs
    if fn == .bits then needs := .integerLimit source .width :: needs
    if let some limit := IntegerLimit.bits? fn then needs := .integerLimit target limit :: needs
    if fn.shifts then
      match args[1]! with
      | .reg i => needs := .property .integer q.decl.slots[i]!.ty :: needs
      | .value n =>
        let count : Ty := if n < 0 then .ofIntDomain (.full ⟨true,.u64⟩) else .word
        needs := .integerLimit count (.operand n) :: needs
      | .endpoint _ => pure ()
    for literal in (if fn.shifts then args.take 1 else args) do
      let .value value := literal | continue
      needs := .integerLimit source (if fn == .set then .stored value else .operand value) :: needs
    return needs.map use

def Site.uses (q : CheckedProc) (p : Checked) (s : Site) (method? := fun n => p.methods.lookup n) : List Use :=
  let bulk : Option (List Use) := (do
    let .step op .. := s.instruction | none
    let (dst,uses) ← bulkUses op
    let .buf elem := q.decl.slots[dst]!.ty | none
    return uses.map fun k => ⟨.property k elem, q.decl.body[s.pc]!.location, .direct "buffer element copy", none⟩)
  let guarded := s.conditional.toList.flatMap fun (app, passed) =>
    (s.held q passed).map (s.guarded q app)
  let direct := match s.operation? q method? with
    | some use@⟨.bytePlain elem, loc, _, _⟩ =>
      if q.decl.body[s.pc]!.words.head? == some "view.int_bytes" then
        [⟨.property .integer elem, loc, .direct "view.int_bytes", none⟩, use]
      else [use]
    | some use => [use]
    | none => s.numericUses q
  direct ++ s.sharedBanks q p ++ bulk.getD [] ++ guarded ++ (s.disposals q).map (s.dispose q)

theorem Site.equalUse {pc : Nat} (src : q.decl.slots[i]!.ty = .slice t) :
    ⟨.property .integer t,q.decl.body[pc]!.location,.direct "slice.equal",none⟩ ∈
    (Site.mk pc (.step (.equalViews dst i j) yes no) none none none).uses q p := by
  simp [Site.uses,Site.operation?,src,-List.getElem!_eq_getElem?_getD]

/-- A reachable integer projection contributes both duties to the caller. -/
theorem Site.integerProjection {q : CheckedProc} {pc i : Nat} (src : q.decl.slots[i]!.ty = .view mutable_ t)
    (open_ : TypeGrowth.isGround t = false)
    (marked : q.decl.body[pc]!.words.head? = some "view.int_bytes") :
    let ins : Instr := .step (.object (.view dst i start count ⟨layout,.toBytes⟩)) yes no
    ∃ site, select procs faults ins pc = some site ∧
      ⟨.property .integer t,q.decl.body[pc]!.location,.direct "view.int_bytes",none⟩ ∈ site.uses q p ∧
      ⟨.bytePlain t,q.decl.body[pc]!.location,.direct "view.open",none⟩ ∈ site.uses q p := by
  refine ⟨_,rfl,?_⟩
  simp [Site.uses,Site.operation?,guard,src,open_,marked,-List.getElem!_eq_getElem?_getD]

end Vive.Core.Requirements
