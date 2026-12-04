-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Allocation.Outcome
import ViveProofs.Packages.Refinements.Carriers

/-! Every assembled procedure publishes an exact contiguous list
    of entry, success and refusal constraints. Edge selection
    computes their respective structural type checks. -/
namespace ViveProofs.Effects.Package.Allocation
open Vive.Surface Vive.Surface.Package.Allocation
open Vive.Core.Result (bind_ok)

open Vive.Surface.Package (ABI Member Interface memberName ranges)
open Vive.Surface.Package.Plan (ResultSlots Arguments)
open Vive.Surface.Layout (carrierCount)
open Vive.Compiler.Package (WordContract)
open ViveProofs.Surface.Layout.Contracts (Checked Values checks_iff)
open ViveProofs.Surface.Layout.Representation (CompleteSource)
inductive Edge where
  | entry
  | exit (ok : Bool)

def Edge.name : Edge → String
  | .entry => "entry"
  | .exit b => direction b

def start (e : TypeEnv) (ty : FunctionType) := endpoint e 0 (layoutTypes ty)

def rows (e : TypeEnv) (ty : FunctionType) (o : Outcome) : Edge → List WordContract
  | .entry => entries e 0 (layoutTypes ty)
  | .exit b => o.rows e ty.result (start e ty) b

def test (e : TypeEnv) (ty : FunctionType) (o : Outcome) (v : Values) : Edge → Prop
  | .entry => InputsHold e v 0 (layoutTypes ty)
  | .exit b => o.check e ty.result (start e ty) v b

def Views (l : ProcedureLayout) (a : Arguments) : Outcome → Prop
  | .split x y =>
    l.exits = some #[x.projection "ok",y.projection "err"] ∧
    l.frame.ok.fields = a.live.toList ++ x.live ∧ l.frame.err.fields = a.live.toList ++ y.live
  | _ => True

theorem projected (h : Convention e symbol ty f.exits i s o) (out : Projects e (wire r) o) :
    Views (Package.Plan.assemble f symbol site a r).layout a o := by
  cases h with
  | loan => exact True.intro
  | returned => exact True.intro
  | split _ ne _ =>
    have yes := congrArg Wire.yes out
    have no := congrArg Wire.no out
    have ps := congrArg Wire.projections out
    simp only [wire,paired] at yes no ps
    refine ⟨?_,?_,?_⟩
    · simp only [Package.Plan.assemble,if_neg ne,Option.some.injEq]
      exact Array.toList_inj.mp ps
    · change (a.live ++ r.yes).toList = _
      rw [Array.toList_append,yes]
    · change (a.live ++ r.no).toList = _
      rw [Array.toList_append,no]

structure Packet (env : TypeEnv) (ty : FunctionType) (f : Member) (symbol : String)
    (abi : ABI) (s : Slots) (o : Outcome) : Prop where
  frame : abi.layout.frame.entry = s.formals.toList.map .slot
  input : start env ty ≤ s.formals.size
  result : Convention env symbol ty.result f.exits (start env ty) s o
  projections : Views abi.layout (Package.Plan.arguments env ty symbol) o
  metadata : abi.contract.ranges =
    rows env ty o .entry ++ rows env ty o (.exit true) ++ rows env ty o (.exit false)

def symbol (m : Interface) (f : Member) := memberName m.package m.name f.name.text

def signature (env : TypeEnv) (m : Interface) (f : Member) := env.signatures[symbol m f]!

theorem member_packet (h : CompleteExits f.exits) (ok : Package.memberABI e m f = .ok abi) :
    ∃ s o, Packet e (signature e m f) f (symbol m f) abi s o := by
  let ty := signature e m f
  let k := symbol m f
  let args := Package.Plan.arguments e ty k
  obtain ⟨r,res,eq⟩ := bind_ok ok
  cases eq
  change Package.Plan.results e ty f k _ args = .ok r at res
  obtain ⟨o,how,view,words⟩ := result_layout h res
  have size := (results res).width
  have inputs := argument_rows e ty k
  have w : args.slots.formals.size = start e ty := inputs.1
  rw [w] at size how words
  refine ⟨r.slots,o,rfl,?_,how,projected how view,?_⟩
  · change start e ty ≤ r.slots.formals.size
    omega
  · change (args.contracts ++ r.contracts).toList = _
    rw [Array.toList_append,inputs.2,words,List.append_assoc]
    rfl

theorem Packet.valid (a : Packet e ty f k abi s o) (c : CompleteSource e) (edge : Edge)
    (m : r ∈ rows e ty o edge) : ValidWord s edge.name r := by
  cases edge with
  | entry => exact entry_valid c _ m a.input
  | exit b => exact a.result.valid c b m

theorem Packet.checks (a : Packet e ty f k abi s o) (c : CompleteSource e) (edge : Edge) :
    (rows e ty o edge).all (·.accepts v) ↔ test e ty o v edge := by
  cases edge with
  | entry => exact entries_iff c _
  | exit b => exact a.result.accepts c b

theorem Packet.select (a : Packet e ty f k abi s o) (c : CompleteSource e) (edge : Edge) :
    abi.contract.ranges.filter (·.«when» == edge.name) = rows e ty o edge := by
  have cut (x y : Edge) : (rows e ty o x).filter (·.«when» == y.name) =
      if x.name = y.name then rows e ty o x else [] := by
    have exact_ r (m : r ∈ rows e ty o x) := (a.valid c x m).1
    split
    · exact List.filter_eq_self.mpr (by intros; simp_all)
    · exact List.filter_eq_nil_iff.mpr (by intros; simp_all)
  rw [a.metadata,List.filter_append,List.filter_append,cut,cut,cut]
  cases edge with
  | entry => simp [Edge.name,direction]
  | exit b => cases b <;> simp [Edge.name,direction]

/-- The assembled metadata checks the parameters on entry and the
    selected physical result on return. -/
theorem Packet.accepts (a : Packet e ty f k abi s o) (c : CompleteSource e) (edge : Edge) :
    (abi.contract.ranges.filter (·.«when» == edge.name)).all (·.accepts v) ↔ test e ty o v edge := by
  rw [a.select c]
  exact a.checks c edge
open Vive.Compiler.Package.Refinement (Contracts)
open ViveProofs.Packages.Refinements (Valid Listed carriers Representable)

/-- A generated condition and all its guards address the assembled
    frame, including after a shared exit has moved a lane. -/
theorem Packet.position (h : Packet e ty f k abi s o) (c : CompleteSource e) (mem : r ∈ abi.contract.ranges) :
    Representable r ∧ Covered r abi.layout.frame.entry.length := by
  rw [h.metadata,List.append_assoc] at mem
  simp only [List.mem_append] at mem
  rw [h.frame,List.length_map,Array.length_toList]
  rcases mem with entry|ok|err
  · exact (h.valid c .entry entry).2
  · exact (h.valid c (.exit true) ok).2
  · exact (h.valid c (.exit false) err).2

/-- The downstream Core validation predicate uses exactly the same
    check when the package registry supplies the generated contract. -/
theorem Packet.registered {rules : Contracts} (h : Packet e ty f k abi s o) (c : CompleteSource e)
    (reg : rules[k]? = some abi.contract) (edge : Edge) :
    Valid rules k edge.name state ↔ test e ty o (carriers state) edge := by
  rw [←h.accepts c edge,List.all_eq_true]
  simp only [Valid,Packages.Refinements.Listed,reg,Option.some.injEq,exists_eq_left',
    List.mem_filter,beq_iff_eq]

end ViveProofs.Effects.Package.Allocation
