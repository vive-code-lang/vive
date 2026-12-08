-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Entries
import Vive.Core.Optimize.Loops.Storage.Transaction

namespace Vive.Core.Loops.Storage

private def resultMask (p : CheckedProc) (pc formal : Nat) :=
  ((p.graph.sites[pc]!).returns.find? (·.home == formal)).map (·.value)

/-- Subtracting one from an even directory size produces an odd mask even
when Core word arithmetic wraps. The null representation has zero capacity. -/
private def oddMask (p : CheckedProc) : SSA.Value → Bool
  | .literal n => n % 2 == 1
  | .result pc _ true => Id.run do
    let .step (.bin .sub _ a b) .. := p.graph.sites[pc]!.instruction | return false
    unless b.value? == some (.literal 1) do return false
    let some (.result sum _ true) := a.value? | return false
    let .step (.bin .add _ x y) .. := p.graph.sites[sum]!.instruction | return false
    return x.value? == y.value? && (x.value?).isSome
  | _ => false

private def fresh (g : Program) (p : Procedure) (pc : Nat) (pair : Pair) :=
  zero g p pc pair.cells && zero g p pc pair.words &&
    (oddMask p.body pair.mask || zero g p pc pair.cells true)

private structure Formals where
  cells : Nat
  words : Nat
  mask : Nat
  actualMask : SSA.Binding

private def formals? (pair : Pair) (args : List SSA.Binding) (ok : Bool) : Option Formals := do
  let cells ← args.findIdx? (·.home == pair.cells)
  let words ← args.findIdx? (·.home == pair.words)
  let mask ← args.findIdx? (fun b => b.output? ok == some pair.mask)
  guard ((args.map (·.home)).eraseDups.length == args.length)
  return ⟨cells,words,mask,← args[mask]?⟩

private def fieldSource (p : CheckedProc) (schema : Schema) (pair : Pair) (pc : Nat) : Bool := Id.run do
  let .step (.unpack root fields) .. := p.graph.sites[pc]!.instruction | return false
  return slotTy p root.home == some schema.record && fieldPair schema fields true == some pair

/-- Backwards induction over every predecessor, with a hypothesis at a
revisited loop head. An incoming path from the procedure entry must still
establish the pair. A field write is transparent only through its own
balanced transaction; no whole procedure is trusted by its name. -/
private partial def holds (g : Program) (s : Schema) (p : Procedure) (pc : Nat) (pair : Pair)
    (initial : Option Pair) (calls : List String) : Bool :=
  p.prove pc pair (fun goal => initial == some goal) fun current goal e => Id.run do
    let (src,exit) := e
    let prior := goal.edge p.body current e
    let before := Evidence.prior src prior
    if exit == .preflight then return before
    let .step op .. := p.body.code[src]! | return before
    if exit == .success && fieldSource p.body s prior src then return .established
    match op with
    | .sinit d _ | .alloc d _ =>
      if d != prior.words && d != prior.cells then return before
      return if fresh g p current prior then .established else .unknown
    | .move origin dest =>
      return (prior.moved origin dest).elim .unknown (Evidence.prior src)
    | .call name _ args _ =>
      if !args.contains prior.cells && !args.contains prior.words then return before
      let some q := g[name]? | return .unknown
      if calls.contains name || q.body.decl.nativeLeaf.isSome then return .unknown
      let .step (.call _ _ bindings []) .. := p.body.graph.sites[src]!.instruction | return .unknown
      let ok := exit == .success
      let some formal := formals? prior bindings ok | return .unknown
      let ends := q.returns.filter (fun (_,o) => o == ok)
      if ends.isEmpty then return .unknown
      let check := fun entry => ends.all fun (ret,_) => Id.run do
        let some m := resultMask q.body ret formal.mask | return false
        return holds g s q ret ⟨formal.cells,formal.words,m⟩ entry (name :: calls)
      if check none then return .established
      let some oldMask := formal.actualMask.input? | return .unknown
      unless check (some ⟨formal.cells,formal.words,.input formal.mask⟩) do return .unknown
      return .prior src {prior with mask := oldMask}
    | .store .. | .sput .. | .stake .. =>
      if exit == .refusal || (!touches op prior.cells && !touches op prior.words) then return before
      let some first := transaction? g p s prior src | return .unknown
      return .prior first prior
    | _ => return if touches op prior.cells || touches op prior.words then .unknown else before

private def closedInput (records : List Record) (target : Ty) : Nat → Ty → Bool
  | 0,_ => false
  | fuel+1,t => if t == target then false else
    match t with
    | .ref e | .buf e | .slots e | .destinations e | .slice e | .compact e => closedInput records target fuel e
    | .named name args => (records.find? (·.name == name)).any fun r =>
        (r.fieldsAt args).all fun f => closedInput records target fuel f.ty
    | .var _ => false
    | _ => true

def publications (g : Program) (s : Schema) : List (String × Nat × Bool) := Id.run do
  let mut results := []
  for (name,p) in g.toList do
    for pc in [:p.body.code.size] do
      let .step (.pack root fields) .. := p.body.graph.sites[pc]!.instruction | continue
      unless slotTy p.body root.home == some s.record do continue
      let checked := (fieldPair s fields false).any fun pair => holds g s p pc pair none [name]
      results := (name,pc,checked) :: results
  return results

inductive Issuance where
  | recognized
  | openRepresentation
  | input (procedure slot : String)
  | opaque (procedure : String)
  | missingPublisher
  | mutation (procedure : String) (pc : Nat)
  deriving BEq, Repr, Inhabited

def Issuance.reason? : Issuance → Option String
  | .recognized => none
  | .openRepresentation => some "the record representation is externally supplied"
  | .input proc slot => some s!"{proc} accepts the collection through input {slot}"
  | .opaque proc => some s!"{proc} can expose storage outside the checked mutation history"
  | .missingPublisher => some "the checked closure contains no collection constructor"
  | .mutation proc pc => some s!"{proc} packs the collection at PC {pc} without a recognized link update"

def assess (graph : Checked) (g : Program) (root : String) (s : Schema) : Issuance := Id.run do
  let .named name _ := s.record | return .openRepresentation
  unless (graph.records.find? (·.name == name)).any (fun r => r.isPrivate && !r.isHostOwned) do return .openRepresentation
  for name in graph.unitEntries root do
    let some entry := g[name]? | return .openRepresentation
    if let some a := entry.body.decl.args.find? (fun a => a.live && !closedInput graph.records s.record (graph.records.length+8) a.ty) then
      return .input name a.name
  if let some p := graph.procs.find? (fun p =>
      (p.decl.nativeLeaf.isSome && !p.decl.args.all (·.ty.isScalar)) ||
      p.code.any (fun i => i matches .step (.bank ..) .. | .step (.protocol ..) ..)) then
    return .opaque p.decl.name
  let witnesses := publications g s
  if witnesses.isEmpty then return .missingPublisher
  if let some (proc,pc,_) := witnesses.find? (!·.2.2) then return .mutation proc pc
  return .recognized

end Vive.Core.Loops.Storage
