-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.WindowFacts
import Vive.Core.Range.Search
import Vive.Analysis.Flow.Graph
import Vive.Analysis.Flow.Solver

/-! Select a shrinking window and certify accesses to its span. -/
namespace Vive.Core.Window

def Config.write (p : Config) (d : Nat) (e : Expr) : Action :=
  if d != p.span && d < p.slots then .write d e else .reset

def Expr.bin : Bin → Arg → Arg → Expr
  | .add,a,b => .add a b
  | .sub,a,b => .sub a b
  | .shr,a,.lit w => if w = 1 then .half a else .unknown
  | _,_,_ => .unknown

def compare (fn : Cmp) (a b : Arg) (ok : Bool) : Action :=
  match (fn.edge ok).strictOperands? a b with
  | some (.lit _, hi) => .positive hi
  | _ => .keep

def Config.action (p : Config) (op : Op) (ok : Bool) : Action :=
  match op with
  | .set d a => p.write d (.copy a)
  | .bin fn d a b => p.write d (Expr.bin fn a b)
  | .select _ d _ _ a b => p.write d (.choose a b)
  | .len d s => p.write d (if s == p.span then .length else .unknown)
  | .load d .. => if ok then p.write d .unknown else .keep
  | .cmp fn a b => compare fn a b ok
  | _ => .reset

def Config.edges (p : Config) (ins : Instr) :=
  Analysis.FlowGraph.coalesce <| ins.mapEdges .keep (fun ok op => p.action op ok)

def Config.graph (p : Config) (proc : CheckedProc) := proc.code.map p.edges

private def solve (p : Config) (g : Analysis.FlowGraph Action) :=
  Analysis.forward g.size (empty p.slots) join (g.transfer fun dst a f =>
    let next := a.apply p.slots f
    if dst == p.header then p.rebase next else next)

def supported : Instr → Bool
  | .step op .. => match op with
    | .set .. | .bin .. | .cmp .. | .select .. | .load .. | .len ..
    | .openSpan .. | .drop .. | .move .. => true
    | _ => false
  | _ => true

structure Plan (proc : CheckedProc) where
  config : Config
  supportedProc : proc.code.all supported = true
  frameSize : config.slots = proc.decl.slots.length
  table : Array (Option Facts)
  closed : solve config (config.graph proc) = some table

/-- Only interior probes that carry the upper bound from a positive window
    qualify. A final access after the loop keeps its ordinary checked path. -/
def Plan.admits (plan : Plan proc) (pc owner : Nat) (idx : Arg) :=
  owner == plan.config.span && (match idx with | .reg i => i == plan.config.probe | _ => false) &&
    (plan.table[pc]?).join.any fun f => f.positive && role f idx == .upper

private def addBase (half : Nat) : Instr → Option (Nat × Nat)
  | .step (.bin .add dst (.reg l) (.reg r)) .. =>
    if r == half then some (dst,l) else if l == half then some (dst,r) else none
  | _ => none

private def guardCount (size : Nat) : Instr → Bool
  | .step (.cmp fn a b) .. =>
    match fn.strictCandidate? a b with
    | some (.lit _, .reg i) => size == i
    | _ => false
  | _ => false

private def candidate (proc : CheckedProc) (supportedCode : proc.code.all supported = true) (half size : Nat) : Option (Plan proc) := do
  let code := proc.code
  code.findSome? fun ins => do
    let (probe,base) ← addBase half ins
    let span ← code.findSome? fun stmt => do
      let .step (.load _ s (.reg i)) .. := stmt | none
      guard (i == probe && (proc.decl.slots[s]?).any (·.ty == .span))
      return s
    let header ← code.findIdx? (guardCount size)
    let p : Config := ⟨span,base,size,probe,header,proc.decl.slotCount⟩
    match hit : solve p (p.graph proc) with
    | some table =>
      let plan : Plan proc := ⟨p,supportedCode,proc.decl.slots_length.symm,table,hit⟩
      guard (Range.Search.anySite code fun pc stmt => match stmt with
        | .step (.load _ s idx) .. => plan.admits pc s idx | _ => false)
      return plan
    | none => none

/-- Demand a halved word count, an addition and a load into a read-only span
    before building any proof tables. Register names and lexical adjacency
    play no role in the proof. -/
def select (proc : CheckedProc) : Option (Plan proc) := do
  guard (Range.Search.eligible proc)
  proc.code.findSome? fun stmt => do
    let .step (.bin .shr half (.reg size) (.lit 1)) .. := stmt | none
    if supportedCode : proc.code.all supported = true then candidate proc supportedCode half size else none

end Vive.Core.Window
