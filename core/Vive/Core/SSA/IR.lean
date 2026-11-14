-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Operands
import Vive.Core.IR.ControlFlow
import Std.Data.TreeMap.AdditionalOperations

namespace Vive.Core.SSA

/-- A static definition. A loop parameter and an instruction result acquire
    a new dynamic instance on each visit to their block. -/
inductive Value where
  | input (slot : Nat)
  | result (pc slot : Nat) (ok : Bool)
  | param (pc slot : Nat)
  | literal (n : UInt64)
  | boolean (b : Bool)
  | vacant
  deriving BEq, DecidableEq, Hashable, Inhabited, Repr

instance : LawfulBEq Value where
  eq_of_beq := by intro a b h; cases a <;> cases b <;> simp_all! [BEq.beq, instBEqValue]
  rfl := by intro a; cases a <;> simp! [BEq.beq, instBEqValue]

def Value.home? : Value → Option Nat
  | .input i | .result _ i _ | .param _ i => some i
  | .literal _ | .boolean _ | .vacant => none

inductive Exit where
  | success | refusal | preflight
  deriving BEq, Hashable, Repr, Inhabited

inductive Edge where
  | entry
  | from (pc : Nat) (exit : Exit)
  deriving BEq, Hashable, Repr, Inhabited

/-- A failed window preflight and a refused callee carry different SSA values,
    even when their continuations share a block. -/
@[inline] def successors (ins : Core.Instr) : List (Nat × Exit) :=
  let ordinary := ins.edges .success fun _ ok => if ok then .success else .refusal
  match ins with
  | .step (.call _ _ _ (_ :: _)) _ no => ordinary ++ [(no, .preflight)]
  | _ => ordinary

structure Parameter where
  value : Value
  incoming : List (Edge × Value)
  deriving Repr, Inhabited

/-- A place has stable identity under borrowing, moves and fault cleanup. -/
structure Place where
  index : Nat
  deriving BEq, Repr, Inhabited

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
  deriving Repr, Inhabited

inductive Binding where
  | place (p : Place)
  | value (home : Nat) (input success refusal : Option Value)
  deriving Repr, Inhabited

def Binding.home : Binding → Nat
  | .place p => p.index
  | .value i .. => i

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

structure Formal where
  input : Bool
  success : Bool
  refusal : Bool
  sharedReference : Bool := false
  deriving Repr, Inhabited

/-- A refused window preflight leaves the call frame at its input occupancy. -/
def Formal.occupied (f : Formal) : Exit → Bool
  | .success => f.success | .refusal => f.refusal | .preflight => f.input

abbrev Signatures := Std.HashMap String (Array Formal)

def signature (d : Proc) (typeAt : Ty → Ty := id) : Array Formal :=
  d.args.toArray.map fun arg =>
    let s := {arg with ty := typeAt arg.ty}
    ⟨s.live, d.liveOnExit true s, d.liveOnExit false s, s.sharedReferenceInput⟩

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
  arguments : Std.HashMap Edge (List (Value × Value))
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

def Graph.ofSites (sites : Array Site) (heads : Array Nat) (params : Array Parameter)
    (values : Values) (calls : Signatures) (fixedInputs : Array Bool := #[]) : Graph := Id.run do
  let mut args := {}
  for p in params do
    for (edge,value) in p.incoming do
      args := args.alter edge fun prev => some ((p.value,value) :: prev.getD [])
  let frame := sites.map Site.lower
  return ⟨⟨sites,heads,params,values,args,calls,fixedInputs⟩,frame,rfl,Thunk.mk fun _ => ProcFlow.ofCode frame,rfl⟩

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
