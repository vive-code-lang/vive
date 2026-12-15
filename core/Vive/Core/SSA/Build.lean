-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program
import Vive.Core.SSA.Builder
import Vive.Core.SSA.Renaming
import Vive.Core.SSA.Homes

/-! Construct an executable graph from reaching definitions. The graph
    records one site per source instruction. `SSA.Allocation` proves which
    read homes may change when these sites lower to a physical frame. -/
namespace Vive.Core.SSA

namespace Builder

-- The operand traversal specializes at each opcode. Keep reaching-definition
-- lookups shared across its arms.
@[noinline] def SiteEffects.bindSlot (info : SiteEffects) (fixed : Array Bool)
    (row : Std.TreeMap Nat Value) (reachable : Bool) (i : Nat) : Binding :=
  let atSlot := keyAt fixed row
  let result := fun (d : Option Definition) => d.map fun
    | .value v => v
    | .copy src => atSlot src
  if reachable then info.withSlot i fun slot =>
    .value i (if slot.read then some (atSlot i) else none) (result slot.yes) (result slot.no)
  else .place ⟨i⟩

-- A grouped release can list many loans. Each clear has the same success-only
-- effect, so it need not search the whole list again for each binding.
def SiteEffects.bindHome (info : SiteEffects) (fixed : Array Bool) (row : Std.TreeMap Nat Value)
    (live : Bool) (permit : Naming) (role : IR.Role) (i : Nat) : Binding :=
  match role with
  | .clear => if live then .value i none (some .vacant) none else .place ⟨i⟩
  | r => (info.bindSlot fixed row live i).atHome permit r

def assignedHomes (fixed : Array Bool) (row : Std.TreeMap Nat Value) (info : SiteEffects) (snapshot : Bool) :=
  info.reads.map fun i =>
    let v := keyAt fixed row i
    let home := if snapshot then none else v.home?.filter fun j => j == i || valueIn fixed row j == some v
    (v,home.getD i)

/-- A child loan is indexed by its two coordinate slots. When one SSA
    value occurs at distinct coordinates, use the explicit places. -/
def namedWords (fixed : Array Bool) (row : Std.TreeMap Nat Value) (homes : List (Value × Nat))
    (reachable snapshot : Bool) (op : Op) : Bool :=
  if snapshot then match op with
    | .openSlice _ 0 (.reg first) (.reg count) | .reverseRange 0 (.reg first) (.reg count) =>
      let same := fun i => (homes.lookup (keyAt fixed row i)).get! == i
      reachable && same first && same count
    | _ => reachable
  else reachable

def assign (layout : Array Slot) (fixed : Array Bool) (returns : Core.Instr → List Nat) (row : Std.TreeMap Nat Value)
    (info : SiteEffects) (reachable snapshot : Bool) (ins : Core.Instr) (guarded : Bool := scopedReads layout) : Site := Id.run do
  let atSlot := keyAt fixed row
  let use := fun i => (⟨i,atSlot i⟩ : Use)
  match ins with
  | .step op yes no =>
    let results := (info.success ++ info.refusal).filterMap fun (_,defn) => match defn with
      | .value v@(.result ..) => some v
      | _ => none
    let homes := assignedHomes fixed row info snapshot
    let active := namedWords fixed row homes reachable snapshot op
    let binding := info.bindHome fixed row reachable (selectSlot guarded layout homes op)
    let word := bindWord fixed row (selectWords active layout homes)
    return ⟨.step (op.mapOperands binding word) yes no, homes, [], results⟩
  | .jump dst => return ⟨.jump dst, [], [], []⟩
  | .ret ok => return ⟨.ret ok, info.reads.map (fun i => (atSlot i,i)), (returns ins).map use, []⟩
  | .fault => return ⟨.fault, [], [], []⟩

/-- A scheduled send observes the sender slot. A host bound or child
    window likewise needs the same places as the guarded access. -/
def preserveHome (children : Bool) (body : Array Line) (slots : Array Slot) (pc : Nat) : Core.Instr → Bool
  | .step (.openSlice _ 0 (.reg _) (.reg _)) .. | .step (.reverseRange 0 (.reg _) (.reg _)) .. => children
  | .step (.protocol (.sendWord ..)) .. | .step (.bin .order _ (.reg _) (.reg _)) .. => true
  | .step (.set ..) .. => body[pc]?.any (·.keySnapshot)
  | .step (.cmp .eq (.reg _) (.reg _)) .. => body[pc]?.any deferredRow
  | .step (.len _ i) .. => slots[i]?.any (fun s => s.ty.hostElement?.isSome)
  | _ => false

def assemble (layout : Array Slot) (preserve : Nat → Core.Instr → Bool) (cfg : CFG) (live : Array Bool) (returns : Core.Instr → List Nat)
    (code : Array Core.Instr) (calls : Signatures) : Graph :=
  let named := nameValues cfg code.size
  let protected_ := scopedReads layout
  let sites := code.mapIdx fun pc ins =>
    assign layout cfg.fixedInputs returns named.1.val[pc]! cfg.effects[pc]! (live[pc]?.getD false) (preserve pc ins) ins protected_
  Graph.ofSites sites cfg.heads named.2.val named.1.val calls cfg.fixedInputs

end Builder

open Builder (assemble assign nameValues preserveHome)

/-- Name slot contents independently of their storage. An address operand
    observes those contents in its original home. A declined preflight keeps
    every incoming value, including the caller's loans. -/
def build (d : Proc) (code : Array Core.Instr) (calls : Signatures := {})
    (retained : String → List Nat := fun _ => []) : Graph := Id.run do
  if code.isEmpty then return Graph.ofSites #[] #[] #[] #[] calls
  let slots := d.slots.toArray
  let live := Builder.active code
  let exits := ExitSlots.ofDecl d
  let returns := exits.read
  let cfg := Builder.configure (Builder.deferredResult d) slots code live returns (Builder.cleanup d) calls retained
  return assemble slots (preserveHome (!d.childWindows.isEmpty) d.body slots) cfg live returns code calls

/-- A site is determined by the source instruction, its footprint and
    the reaching definitions recorded in the graph. Empty graphs obey
    the same pointwise rule. -/
theorem build_sites (d : Proc) (code : Array Core.Instr) (calls : Signatures) (keep) :
    let g := build d code calls keep
    let cfg := Builder.configuration d code calls keep
    let slots := d.slots.toArray
    g.sites = code.mapIdx fun pc ins =>
      assign slots g.fixedInputs (Builder.returned d) g.values[pc]! cfg.effects[pc]!
        ((Builder.active code)[pc]?.getD false) (preserveHome (!d.childWindows.isEmpty) d.body slots pc ins) ins := by
  unfold build
  split
  · rename_i empty
    have eq : code = #[] := by simpa using empty
    subst code
    rfl
  rfl

def Graph.Generated (g : Graph) := ∀ param ∈ g.parameters, Parameter.Built param

private theorem generated_assembly : (assemble layout preserve cfg live returns code calls).Generated :=
  (nameValues cfg code.size).2.property

theorem generated (d : Proc) (code : Array Core.Instr) (calls : Signatures) (retained : String → List Nat) :
    (build d code calls retained).Generated := by
  unfold build
  dsimp only
  split
  · simp [Graph.Generated,Id.run,Graph.ofSites]
  · exact generated_assembly

end Vive.Core.SSA

namespace Vive.Core

def CheckedProc.ofFrame (decl : Proc) (code : Array Instr) (cleanup : Cleanup)
    (occupancy : Array Occupancy := #[]) (calls : SSA.Signatures := {}) : CheckedProc :=
  ⟨decl, SSA.build decl code calls, cleanup, occupancy, [], false⟩

def CheckedProc.ofCode (decl : Proc) (code : Array Instr) (unwind : Array (List Nat) := #[])
    (occupied : Array Nat := #[]) (calls : SSA.Signatures := {}) : CheckedProc :=
  .ofFrame decl code (.explicit unwind) (occupied.map Occupancy.narrow) calls

/-- A control-flow or operand edit creates a new graph with new SSA bindings.
    Certificates remain indexed by the exact checked procedure they describe. -/
def CheckedProc.withCode (p : CheckedProc) (code : Array Instr)
    (retained : String → List Nat := fun _ => []) : CheckedProc :=
  {p with graph := SSA.build p.decl code p.graph.calls retained, excludesExplicitFault := false}

/-- Targets that do not execute ISA instructions take the unchanged refusal
    exit. Native optimization keeps the original opaque effect boundary. -/
def CheckedProc.declineAssembly (proc : CheckedProc) : CheckedProc :=
  match proc.decl.nativeLeaf with
  | some (.assembly _) =>
    let decl := {proc.decl with nativeLeaf := none}
    let live := decl.args.zipIdx.foldl (fun mask (s,i) => if s.live then mask ||| (1 <<< i) else mask) (0 : Nat)
    CheckedProc.ofCode decl #[.ret false] #[[]] #[live] proc.graph.calls
  | _ => proc

def Checked.declineAssembly (p : Checked) : Checked :=
  {p with procs := p.procs.map CheckedProc.declineAssembly}

end Vive.Core
