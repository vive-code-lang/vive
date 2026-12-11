-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.DeferredIndex
import Vive.Core.Difference.Plan
import Vive.Core.Optimize.ReturnBounds.Certificate

namespace Vive.Core.ReturnBounds

private def viewType (ty : Ty) := ty.isMemoryView || (ty matches .slice _)

def Fact.atExit (f : Fact) (d : Proc) (ok : Bool) : Bool :=
  (d.args[f.view]?).any (fun s => viewType s.ty && d.liveOnExit ok s) &&
  (d.args[f.index]?).any (fun s => s.ty == .word && d.liveOnExit ok s)

/-- A bodyless worker can publish only facts for its selected symbol and
    the live view and word positions of that particular exit. -/
def Summary.forCall (summary : Summary) (d : Proc) (symbol : String) : Option Summary := do
  guard (summary.worker == symbol)
  return {summary with success := summary.success.filter (·.atExit d true),
                        refusal := summary.refusal.filter (·.atExit d false)}

private def meet (left right : Row) : Row :=
  left.filterMap fun f => do
    let g ← right.find? fun g => g.view == f.view && g.index == f.index
    return {f with width := min f.width g.width}

def carry (p : CheckedProc) (calls : Calls) (inputs : InputPlan) : Option (Certificate p calls inputs) := do
  guard (p.code.any fun
    | .step (.octetFind ..) .. => true
    | .step (.call n [] _ []) .. => !(calls n true).isEmpty || !(calls n false).isEmpty
    | _ => false)
  let next := transfer p calls inputs
  let table ← (Analysis.iterate p.code.size [] (fun _ _ => meet) next).2
  if closed : Analysis.closedBy covers [] next table then some ⟨table,closed⟩ else none

/-- Only a call argument, byte-search result or register copy can carry
    an index promise to a later access. Other indices need no callee search. -/
def forAccesses (p : CheckedProc) (calls : Calls) (inputs : InputPlan) : Option (Certificate p calls inputs) := do
  let indices := deferredIndex fun _ => p.code.foldl (init := ({} : Std.HashSet Nat)) fun slots ins =>
    match (Optimizer.Access.atInstr ins).map (·.index) with
    | some (.reg i) => slots.insert i
    | _ => slots
  guard (p.code.any fun
    | .step (.set d (.reg _)) .. | .step (.octetFind d ..) .. => indices.get.contains d
    | .step (.call _ [] args []) .. => args.any indices.get.contains
    | _ => false)
  carry p calls inputs

def Fact.demand (f : Fact) (pc : Nat) : GapPlan.Demand :=
  .indexed pc f.view (.reg f.index) f.width

structure Proofs (p : CheckedProc) (calls : Calls) (inputs : InputPlan) where
  localGaps : GapPlan.Plan p
  incoming : Option (Certificate p calls inputs)

def Proofs.atPC (proof : Proofs p calls inputs) (pc : Nat) (f : Fact) : Bool :=
  proof.localGaps.proves (f.demand pc) || proof.incoming.any (fun c => proves (c.atPC pc) f)

/-- Intersect facts over every return of the same kind. A truncated or
    unsuccessful search cannot prove a fact by omitting an awkward exit. -/
def exits (p : CheckedProc) (ok : Bool) :=
  (List.range p.code.size).filter fun (pc : Nat) => match p.code[pc]? with
    | some (.ret side) => side == ok
    | _ => false

def Proofs.accepts (proof : Proofs p calls inputs) (ok : Bool) (f : Fact) :=
  f.atExit p.decl ok && (exits p ok).all (fun pc => proof.atPC pc f)

private def candidates (p : CheckedProc) : List Fact :=
  let args := p.decl.args.zipIdx
  let views := args.filter (viewType ·.1.ty)
  let indices := args.filter (·.1.ty == .word)
  views.flatMap fun (_,view) => indices.map fun (_,i) => ⟨view,i,1⟩

/-- The discovery pass proposes a width from the available gaps. Acceptance
    replays the exact demand at each return on the checked body. -/
def Proofs.returned (proof : Proofs p calls inputs) (ok : Bool) (pairs : List Fact) : Row :=
  let pcs := exits p ok
  if pcs.isEmpty then [] else pairs.filterMap fun f => do
    guard (f.atExit p.decl ok)
    let fits := fun width => pcs.all fun pc => proof.atPC pc {f with width}
    guard (fits 1)
    let width := ([8,6,4,3,2].find? fits).getD 1
    return {f with width}

/-- Try empty views and zero counters. Give other parameters the
    largest possible literal lower bound, including `word.max + 1`.
    These natural numbers model the premises of the gap analysis. -/
def emptyViews (p : CheckedProc) : GapPlan.Model :=
  let paired := p.code.foldl (init := ({} : Std.HashSet Nat)) fun seen ins =>
    if let .step (.cmp _ (.reg i) (.reg j)) .. := ins then (seen.insert i).insert j else seen
  let args := p.decl.args.length
  ⟨(fun i => if i < args && !paired.contains i then UInt64.size else 0),0⟩

/-- Alternatively, set argument indices and observed lengths equal to
    the extent. No positive gap fits in either model. -/
def equalIndices (p : CheckedProc) : GapPlan.Model :=
  let lengths := p.code.foldl (init := ({} : Std.HashSet Nat)) fun seen ins =>
    if let .step (.len n _) .. := ins then seen.insert n else seen
  let args := p.decl.args.length
  ⟨(fun i => if i < args || lengths.contains i then UInt64.size else 0),UInt64.size⟩

/-- A local promise must hold at every return of one kind. A model
    reaching even one such site therefore rules out that kind. -/
def noLocalBounds (p : CheckedProc) (yes no : List Nat) : Bool :=
  let empty := (emptyViews p).reached p
  let equal := deferredIndex fun _ => (equalIndices p).reached p
  let excluded := fun (pcs : List Nat) => pcs.isEmpty ||
    pcs.any (fun pc => empty[pc]? == some true) || pcs.any (fun pc => equal.get[pc]? == some true)
  excluded yes && excluded no

def infer (p : CheckedProc) (calls : Calls) (inputs : InputPlan) : Option Summary := do
  guard (p.decl.nativeLeaf.isNone && p.decl.params.isEmpty)
  let pairs := candidates p
  guard (!pairs.isEmpty)
  let incoming := carry p calls inputs
  let measured := p.code.any (· matches .step (.len ..) .. | .step (.openWindow ..) ..)
  guard (measured || incoming.isSome)
  let yes := exits p true
  let no := exits p false
  guard (incoming.isSome || !noLocalBounds p yes no)
  let uses := if !measured then #[] else
    ((yes ++ no).flatMap fun pc => pairs.map (·.demand pc)).toArray
  let proof := Proofs.mk (GapPlan.forSites p uses) incoming
  let success := proof.returned true pairs
  let refusal := proof.returned false pairs
  guard (!success.isEmpty || !refusal.isEmpty)
  return ⟨p.decl.name,success,refusal⟩

def Index.add (imports : CheckedProc → Option Summary) (inputs : InputPlan)
    (deps known : Index) (p : CheckedProc) : Index :=
  if !p.decl.args.any (viewType ·.ty) || !p.decl.args.any (·.ty == .word) then known else
  known.insertIfNew p.decl.name (Thunk.mk fun _ =>
    (imports p).orElse fun _ => infer p deps.lookup inputs)

def Index.assemble (order : List (List CheckedProc)) (imports : CheckedProc → Option Summary)
    (inputs : InputPlan) : Index :=
  order.foldl (fun deps batch => batch.foldl (Index.add imports inputs deps) deps) {}

end Vive.Core.ReturnBounds
