-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Names
import Vive.Core.IR.Declarations
import Vive.Core.IR.Operands
import Vive.Core.IR.ControlFlow
import Std.Data.TreeMap.AdditionalOperations

namespace Vive.Core.SSA

/-- A failed window preflight and a refused callee carry different SSA values,
    even when their continuations share a block. -/
@[inline] def successors (ins : Core.Instr) : List (Nat × Exit) :=
  let ordinary := ins.edges .success fun _ ok => if ok then .success else .refusal
  match ins with
  | .step (.call _ _ _ (_ :: _)) _ no => ordinary ++ [(no, .preflight)]
  | _ => ordinary

/-- A place has stable identity under borrowing, moves and fault cleanup. -/
structure Place where
  index : Nat
  deriving BEq, Repr, Inhabited, DecidableEq

/-- The checker supplies a coalesced home for every use. Copies can give the
    same value several simultaneous homes, and distinct values can reuse one
    home at disjoint program points. -/
structure Use where
  home : Nat
  value : Value
  deriving Repr, Inhabited

inductive Word where
  | literal (n : UInt64)
  | use (value : Value)
  | load (place : Place)
  deriving Repr, Inhabited, DecidableEq

inductive Binding where
  | place (p : Place)
  | value (home : Nat) (input success refusal : Option Value)
  deriving Repr, Inhabited

def Binding.home : Binding → Nat
  | .place p => p.index
  | .value i .. => i

/-- A place has no stable value identity across writes. -/
def Word.value? : Word → Option Value
  | .literal n => some (.literal n)
  | .use v => some v
  | .load _ => none

def Binding.input? : Binding → Option Value
  | .value _ v .. => v
  | .place _ => none

def Binding.output? (b : Binding) (ok : Bool) : Option Value :=
  match b with
  | .value _ _ yes no => if ok then yes else no
  | .place _ => none

abbrev Instr := IR.Instruction (Operation Binding Word)

structure Site where
  instruction : Instr
  /-- The allocation for live-in SSA operands of this instruction. An SSA
      operand names only its definition. Multiple equal homes can coalesce. -/
  homes : List (Value × Nat) := []
  /-- Values carried by a return, in formal order. -/
  returns : List Use := []
  /-- Definitions renewed each time this instruction executes. -/
  results : List Value := []
  deriving Repr, Inhabited

def Site.homeOf (site : Site) (v : Value) : Nat := (site.homes.lookup v).get!

def Site.lowerWord (site : Site) : Word → Arg
  | .literal n => .lit n
  | .use v => .reg (site.homeOf v)
  | .load p => .reg p.index

def Site.lowerBinding (site : Site) (role : IR.Role) (b : Binding) : Nat :=
  match role,b with
  | .read, .value _ (some v) .. => site.homeOf v
  | _,_ => b.home

def Site.lower (site : Site) : Core.Instr := match site.instruction with
  | .step op yes no => .step (op.mapOperands site.lowerBinding site.lowerWord) yes no
  | .jump target => .jump target
  | .ret ok => .ret ok
  | .fault => .fault

/-- A parameter is addressed by name during value analysis and by
    destination block during parallel transfer. Both views share it. -/
structure Parameter.Index where
  byValue : Std.HashMap Value Parameter := {}
  byBlock : Array (List Parameter) := #[]

@[inline] def Parameter.Index.insert (index : Index) (p : Parameter) : Index :=
  let ⟨names,blocks⟩ := index
  let blocks := match p.value with
    | .param pc _ => blocks.modify pc (p :: ·)
    | _ => blocks
  ⟨names.insert p.value p,blocks⟩

def Parameter.Index.build (size : Nat) (params : Array Parameter) : Index :=
  if params.isEmpty then {}
  else params.foldl insert {byBlock := Array.replicate size []}

structure Formal where
  input : Bool
  success : Bool
  refusal : Bool
  sharedReference : Bool := false
  deriving Repr, Inhabited, DecidableEq

/-- A refused window preflight leaves the call frame at its input occupancy. -/
def Formal.occupied (f : Formal) : Exit → Bool
  | .success => f.success | .refusal => f.refusal | .preflight => f.input

abbrev Signatures := Std.HashMap String (Array Formal)

def signature (d : Proc) (typeAt : Ty → Ty := id) : Array Formal :=
  let yes := d.exitNames true
  let no := d.exitNames false
  d.args.toArray.map fun arg =>
    let s := {arg with ty := typeAt arg.ty}
    ⟨s.live, yes.contains arg.name, no.contains arg.name, s.sharedReferenceInput⟩

def signatures (procs : List Proc) : Signatures :=
  procs.foldl (fun calls d => calls.insert d.name (signature d)) {}

/-- Only demanded scalar homes have entries at an instruction. -/
abbrev Values := Array (Std.TreeMap Nat Value)

@[inline] def Values.lookup (values : Values) (pc home : Nat) :=
  values[pc]?.bind fun row => row[home]?

@[inline] def Values.record (values : Values) (pc home : Nat) (v : Value) :=
  values.modify pc (·.insert home v)

/-- Checked operations, basic-block entries and the values carried by their edges. -/
structure Body where
  sites : Array Site
  heads : Array Nat
  parameters : Array Parameter
  values : Values
  joins : Thunk Parameter.Index
  calls : Signatures
  fixedInputs : Array Bool

/-- The executable frame allocation is derived from this body. Keeping its
    equality witness lets the reference machine fetch a coalesced instruction
    in constant time while proofs can reason directly about the SSA site. -/
structure Graph extends Body where
  private mk ::
  frame : Array Core.Instr
  frame_eq : frame = sites.map Site.lower
  flow : Thunk (Result ProcFlow)
  flow_eq : flow.get = ProcFlow.ofCode frame
  joins_eq : joins.get = Parameter.Index.build sites.size parameters

/-- Keep an existing allocation when lowering these sites provably gives
    the same frame. Both graph constructors share the deferred indices. -/
abbrev Graph.allocated (sites : Array Site) (frame : Array Core.Instr)
    (lowered : frame = sites.map Site.lower) (heads : Array Nat) (params : Array Parameter)
    (values : Values) (calls : Signatures) (fixedInputs : Array Bool := #[]) : Graph :=
  let size := sites.size
  { sites, heads, parameters := params, values, calls, fixedInputs
    frame, frame_eq := lowered
    flow := Thunk.mk fun _ => ProcFlow.ofCode frame, flow_eq := rfl
    joins := Thunk.mk fun _ => Parameter.Index.build size params, joins_eq := rfl }

def Graph.ofSites (sites : Array Site) (heads : Array Nat) (params : Array Parameter)
    (values : Values) (calls : Signatures) (fixedInputs : Array Bool := #[]) : Graph :=
  Graph.allocated sites (sites.map Site.lower) rfl heads params values calls fixedInputs

/-- Block parameters in reverse construction order. -/
def Graph.parametersAt (g : Graph) (pc : Nat) : List Parameter :=
  g.joins.get.byBlock[pc]?.getD []

def Graph.parameter? (g : Graph) (v : Value) : Option Parameter :=
  g.joins.get.byValue[v]?

def Graph.withCalls (g : Graph) (calls : Signatures) : Graph := {g with calls}

instance : Inhabited Graph := ⟨Graph.ofSites #[] #[] #[] #[] {}⟩
instance : Repr Graph where
  reprPrec g _ := repr (g.sites,g.parameters)

@[inline] def valueIn (fixed : Array Bool) (row : Std.TreeMap Nat Value) (home : Nat) : Option Value :=
  if fixed[home]?.getD false then some (.input home) else row[home]?

def Graph.valueAt? (g : Graph) (pc home : Nat) := g.values[pc]?.bind (valueIn g.fixedInputs · home)

/-- Enumerate a site's bindings only when a consumer needs the whole row.
    Unwritten inputs share one definition throughout the graph. -/
def Graph.bindingsAt (g : Graph) (pc : Nat) : Std.TreeMap Nat Value := Id.run do
  let mut row := g.values[pc]!
  for h : i in [:g.fixedInputs.size] do
    if g.fixedInputs[i] then row := row.insert i (.input i)
  return row

end Vive.Core.SSA
