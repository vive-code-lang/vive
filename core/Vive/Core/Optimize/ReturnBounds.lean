-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Difference.Plan
import Vive.Core.Optimize.Inputs
import Std.Data.TreeMap.Basic

namespace Vive.Core.ReturnBounds

/-- At one ordinary exit, index + width ≤ length(view), in the
    units of the view. The coordinates name returned formal positions. -/
structure Fact where
  view : Nat
  index : Nat
  width : Nat
  deriving DecidableEq, Repr, Inhabited

abbrev Row := List Fact

structure Summary where
  worker : String
  success : Row
  refusal : Row
  deriving BEq, Repr, Inhabited

def Summary.atExit (s : Summary) (ok : Bool) := if ok then s.success else s.refusal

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

abbrev Calls := String → Bool → Row

def Fact.stronger (f g : Fact) :=
  f.view == g.view && f.index == g.index && g.width ≤ f.width

def proves (row : Row) (f : Fact) := row.any (·.stronger f)

private def meet (left right : Row) : Row :=
  left.filterMap fun f => do
    let g ← right.find? fun g => g.view == f.view && g.index == f.index
    return {f with width := min f.width g.width}

/-- The final occurrence supplies the restored actual. An earlier aliased
    formal cannot promise a fact about the value written back after it. -/
def actual? (args : List Nat) (formal : Nat) : Option Nat := do
  let i ← args[formal]?
  guard (!(args.drop (formal+1)).contains i)
  return i

def Fact.map? (f : Fact) (args : List Nat) : Option Fact := do
  let view ← actual? args f.view
  let index ← actual? args f.index
  return ⟨view,index,f.width⟩

def retained (row : Row) (writes : List Nat) : Row :=
  row.filter fun f => !writes.contains f.view && !writes.contains f.index

def copy (row : Row) (dst src : Nat) : Row :=
  (row.filterMap fun f =>
    if f.index == src && f.view != dst then some {f with index := dst} else none) ++ retained row [dst]

def step (calls : Calls) (inputs : InputPlan) (row : Row) (op : Op) (ok : Bool) : Row :=
  match op with
  | .set d (.reg i) => copy row d i
  | .octetFind d v .. =>
    if ok && d != v then ⟨v,d,1⟩ :: retained row [d] else retained row [d]
  | .call name ts args ws =>
    let known := retained row (inputs.writes name args)
    -- Window refusal includes preflight. No exit promise holds on that
    -- path, and restored parent descriptors differ from window formals.
    let new := if ts.isEmpty && ws.isEmpty then (calls name ok).filterMap (·.map? args) else []
    new ++ known.filter (!proves new ·)
  | _ => (Range.writtenSlots ok op).elim [] (retained row)

def transfer (p : CheckedProc) (calls : Calls) (inputs : InputPlan) (pc : Nat) (row : Row) : List (Nat × Row) :=
  match p.code[pc]? with
  | some (.jump dst) => [(dst,row)]
  | some (.step op yes no) => [(yes,step calls inputs row op true),(no,step calls inputs row op false)]
  | _ => []

def covers (required provided : Row) := required.all (proves provided)

structure Certificate (p : CheckedProc) (calls : Calls) (inputs : InputPlan) where
  table : Array (Option Row)
  closed : Analysis.closedBy covers [] (transfer p calls inputs) table = true

def carry (p : CheckedProc) (calls : Calls) (inputs : InputPlan) : Option (Certificate p calls inputs) := do
  guard (p.code.any fun
    | .step (.octetFind ..) .. => true
    | .step (.call n [] _ []) .. => !(calls n true).isEmpty || !(calls n false).isEmpty
    | _ => false)
  let next := transfer p calls inputs
  let table ← (Analysis.iterate p.code.size [] (fun _ _ => meet) next).2
  if closed : Analysis.closedBy covers [] next table then some ⟨table,closed⟩ else none

def Certificate.atPC (c : Certificate p calls inputs) (pc : Nat) : Row :=
  c.table[pc]?.join.getD []

def Certificate.admits (c : Certificate p calls inputs) (pc : Nat) (a : Optimizer.Access) :=
  match a.index with
  | .reg i => proves (c.atPC pc) ⟨a.owner,i,a.width⟩
  | .lit _ => false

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

def infer (p : CheckedProc) (calls : Calls) (inputs : InputPlan) : Option Summary := do
  guard (p.decl.nativeLeaf.isNone && p.decl.params.isEmpty)
  let pairs := candidates p
  guard (!pairs.isEmpty)
  let incoming := carry p calls inputs
  let measured := p.code.any (· matches .step (.len ..) .. | .step (.openWindow ..) ..)
  guard (measured || incoming.isSome)
  let uses := if !measured then #[] else
    ((exits p true ++ exits p false).flatMap fun pc => pairs.map (·.demand pc)).toArray
  let proof := Proofs.mk (GapPlan.forSites p uses) incoming
  let success := proof.returned true pairs
  let refusal := proof.returned false pairs
  guard (!success.isEmpty || !refusal.isEmpty)
  return ⟨p.decl.name,success,refusal⟩

/-- Each component sees only earlier workers. A persistent index keeps
    these lazy views without copying the entire prefix at each insertion. -/
abbrev Index := Std.TreeMap String (Thunk (Option Summary))

def Index.lookup (rows : Index) (name : String) (ok : Bool) : Row :=
  (rows[name]?.bind (·.get)).elim [] (·.atExit ok)

def Index.add (imports : CheckedProc → Option Summary) (inputs : InputPlan)
    (deps known : Index) (p : CheckedProc) : Index :=
  if !p.decl.args.any (viewType ·.ty) || !p.decl.args.any (·.ty == .word) then known else
  known.insertIfNew p.decl.name (Thunk.mk fun _ =>
    (imports p).orElse fun _ => infer p deps.lookup inputs)

def Index.assemble (order : List (List CheckedProc)) (imports : CheckedProc → Option Summary)
    (inputs : InputPlan) : Index :=
  order.foldl (fun deps batch => batch.foldl (Index.add imports inputs deps) deps) {}

end Vive.Core.ReturnBounds
