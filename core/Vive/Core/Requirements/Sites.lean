-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallEffects
import Vive.Core.Requirements.Graph

namespace Vive.Core.Requirements

/-- A reachable use and the substitutions and unwind effects already resolved by Core. -/
structure Site where
  pc : Nat
  instruction : Instr
  transferred : Option (List Nat)
  bindings : Option (List (String × Ty)) := none

private def keyInstruction : Op → Bool
  | .hash .. | .equal .. | .compareKeys .. | .hashRef .. | .relateRefs .. => true
  | _ => false

def select (procs : Std.HashMap String CheckedProc) (faulty : CallRestrictions) : Instr → Nat → Option Site :=
  fun ins pc =>
    let transferred := ins.faultArgsWith faulty.contains
    match ins with
    | .step (.call name args ..) .. =>
      let bindings := if args.isEmpty then some [] else procs[name]?.map (fun q => q.decl.params.zip args)
      some ⟨pc, ins, transferred, bindings⟩
    | .step op .. => if transferred.isSome || (op matches .drop _ | .clear _ | .scalar _ (.copy _) | .scalar _ (.project ..)) || keyInstruction op || (bulkUses op).isSome then
        some ⟨pc,ins,transferred,none⟩ else none
    | _ => if transferred.isSome then some ⟨pc,ins,transferred,none⟩ else none

def Site.disposals (q : CheckedProc) (s : Site) : List Ty :=
  let ty := fun i => q.decl.slots[i]!.ty
  let direct := match s.instruction with | .step (.drop i) .. => [ty i] | _ => []
  match s.transferred with
  | none => direct
  | some passed => direct ++ ((q.unwind[s.pc]!).filter (!passed.contains ·)).map ty

def Site.call (q : CheckedProc) (s : Site) : Option (String × Call) := do
  let .step (.call name _ ..) .. := s.instruction | none
  let bindings ← s.bindings
  guard (!bindings.isEmpty)
  return (name, ⟨q.decl.name, q.decl.body[s.pc]!.location, bindings⟩)

private def Site.operation? (q : CheckedProc) (p : Checked) (s : Site) : Option Use := do
  let .step op .. := s.instruction | none
  let loc := q.decl.body[s.pc]!.location
  let ty := fun i => q.decl.slots[i]!.ty
  let referent := fun i => (ty i).referent
  let property := fun k t why => Use.mk (.property k t) loc (.direct why) none
  match op with
  | .scalar i (.project ..) | .scalar i (.copy _) => return property .duplicate (ty i) "dup"
  | .clear i => return property .forget (ty i) "clear"
  | .hash _ i => return property .key (ty i) "value.hash"
  | .equal i _ => return property .key (ty i) "value.eq"
  | .compareKeys _ i _ => return property .key (ty i) "value.cmp"
  | .hashRef _ i => return property .key (referent i) "ref.hash"
  | .relateRefs .equal _ i _ => return property .key (referent i) "ref.eq"
  | .relateRefs .compare _ i _ => return property .order (referent i) "ref.cmp"
  | .call name args .. =>
    guard ((p.methods.lookup name).any (!·.hasDefault))
    return ⟨.binding name args, loc, .call name, none⟩
  | _ => none

def Site.dispose (q : CheckedProc) (s : Site) (t : Ty) : Use :=
  ⟨.property .dispose t, q.decl.body[s.pc]!.location,
   if s.instruction matches .step (.drop _) .. then .direct "drop" else .direct "fault unwind", none⟩

def Site.uses (q : CheckedProc) (p : Checked) (s : Site) : List Use :=
  let bulk : Option (List Use) := (do
    let .step op .. := s.instruction | none
    let (dst,uses) ← bulkUses op
    let .buf elem := q.decl.slots[dst]!.ty | none
    return uses.map fun k => ⟨.property k elem, q.decl.body[s.pc]!.location, .direct "buffer element copy", none⟩)
  (s.operation? q p).toList ++ bulk.getD [] ++ (s.disposals q).map (s.dispose q)

end Vive.Core.Requirements
