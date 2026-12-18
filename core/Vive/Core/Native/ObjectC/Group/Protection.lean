-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.BitMask.Indices
import Vive.Core.Native.ObjectC.Locals.Stability
import Vive.Core.Native.ObjectC.Partition.Plan
import Vive.Core.Native.Transfers.Retention

namespace Vive.Core.Native.ObjectC.Group
open Locals (origin after)

structure Plan where
  homes : Array (List Nat)
  reads : Option (Array (List Nat)) := none
  origins : Array (List Nat) := #[]

def guards (table : Plan) (pc : Nat) := table.homes[pc]?.getD []

def needs (table : Plan) (pc i : Nat) : Prop :=
  match table.reads with
  | none => True
  | some rows => i ∈ rows[pc]?.getD []

instance : Decidable (needs t pc i) := by unfold needs; split <;> infer_instance

/-- An empty list leaves the possible local homes unrestricted.
    At entry we may receive any pointer allowed by the worker ABI. -/
def possible (t : Plan) (i : Nat) := if t.origins.isEmpty ∨ needs t 0 i then [] else t.origins[i]?.getD []
def allows (t : Plan) (i k : Nat) := possible t i = [] ∨ k ∈ possible t i

instance : Decidable (allows t i k) := by unfold allows; infer_instance

def focus (t : Plan) (i : Nat) (pins : List Nat) :=
  match possible t i with
  | [] => pins
  | xs => pins.filter xs.contains

theorem focus_mem : k ∈ focus t i pins ↔ k ∈ pins ∧ allows t i k := by
  unfold focus allows
  cases possible t i <;> simp

def carries (tab : Plan) (pc dst : Nat) (pins : List Nat) (grant : Nat → Bool := fun _ => false) : Prop :=
  ∀ i, needs tab dst i → focus tab i pins ⊆ guards tab dst ∧ (needs tab pc i ∨ grant i)

local instance (a b : List Nat) : Decidable (a ⊆ b) :=
  -- Home sets are in slot order, with at most one new origin at the front.
  if h : a.tail.Sublist b then
    decidable_of_iff (a.head?.all b.contains) (by
      cases a with
      | nil => simp
      | cons i xs => simp [List.cons_subset,show xs ⊆ b from h.subset])
  else decidable_of_iff (a.all b.contains) (by simp; rfl)

instance : Decidable (carries tab pc dst pins grant) := by
  unfold carries needs
  cases h : tab.reads
  · simp [focus,possible,needs,h]; infer_instance
  · infer_instance

theorem focus_sub : focus t i pins ⊆ pins := fun _ h => (focus_mem.mp h).1

/-- An inherited address can come from any live pointer argument. -/
def sources (t : Plan) (pc i : Nat) (args : List Argument) :=
  ∀ b ∈ args, needs t pc b.slot → focus t b.slot (guards t pc) ⊆ focus t i (guards t pc)

instance : Decidable (sources t pc i args) := by
  if h : possible t i = [] then
    exact .isTrue (by intro b _ _; rw [show focus t i _ = guards t pc by simp [focus,h]]; exact focus_sub)
  else unfold sources; infer_instance

def fitsHome (t : Plan) (dst : Nat) (first second given : Option Nat) (pins : List Nat) :=
  ∀ i ∈ first.toList ++ second.toList ++ given.toList, needs t dst i →
    possible t i = [] ∨ given = some i ∧ ∀ k ∈ pins, allows t i k

instance : Decidable (fitsHome t dst first second given pins) := by unfold fitsHome; infer_instance

def inputPins (t : Plan) (pc : Nat) (ctx : Machine.Scope) (arg : Option Nat) :=
  match arg with
  | some i => if (ctx.kind i).points then focus t i (guards t pc) else []
  | none => []

def newHomes (ctx : Machine.Scope) (t : Plan) (pc : Nat) (op : Core.Op) (y n : Nat)
    (src second : Option Nat) (given : Bool → Option Nat) :=
  ∀ ok, fitsHome t (if ok then y else n) (Machine.writesSlot op) second (given ok) (after (inputPins t pc ctx src) op ok)

instance : Decidable (newHomes ctx t pc op y n src second given) := by
  if h : t.origins = #[] then
    exact .isTrue (by intro _ _ _ _; left; simp [possible,h])
  else unfold newHomes; infer_instance

/-- Forward the set of direct loan homes through the control-flow graph.
    Certification still checks each use, grant and transition. -/
def protect (q : CheckedProc) (aliases : Partition.Plan) : Plan := Id.run do
  let n := q.code.size
  let mut roots := Array.replicate n 0
  for ins in q.code, i in [:n] do
    if let .step op y _ := ins then
      if let some root := origin op then
        let owner := match Partition.phase aliases i with
          | some row => if row.slots.contains root then row.owner else root
          | none => root
        roots := roots.modify y (· ||| BitMask.bit owner)
  if roots.all (· == 0) then return {homes := Array.replicate n []}
  -- Include both physical exits that name a block, even for a total primitive.
  let edges := q.code.map fun ins =>
    (ins.mapEdges () fun _ _ => ()).filterMap fun (dst,_) => if dst < n then some dst else none
  let prev := Analysis.Links.transpose n (edges[·]!)
  let transfer := fun pc (live : Array Nat) =>
    prev[pc]!.foldl (fun bits k => bits ||| live[k]!) live[pc]!
  let pins := Analysis.Backward.walk transfer edges (List.range n) roots
  return {homes := pins.map (BitMask.indices q.decl.slots.length)}

/-- Use checked occupancy to propose shorter lifetimes for loans whose
    homes can change and for initially vacant pointer results. The
    verifier checks each use and edge independently. -/
def Plan.restrict (t : Plan) (q : CheckedProc) (resolve : Unit → Machine.Scope) : Plan := Id.run do
  let mut narrow := q.decl.args.any fun a => !a.live && a.ty.isLoanResult
  for ins in q.code, pc in [:q.code.size] do
    if let .step op .. := ins then
      let homes := guards t pc
      let mayWrite := match op with
        | .call _ _ args _ => args.any homes.contains
        | _ => (Machine.writesSlot op).any homes.contains
      if mayWrite then
        narrow := true
        break
  unless narrow do return t
  let ctx := resolve ()
  let pointers := Analysis.Indexed.foldlArray ctx.kinds 0 fun bits i k =>
    if k.points && (ctx.kind i).points then bits ||| BitMask.bit i else bits
  let reads := q.occupancy.map fun mask => BitMask.indices ctx.kinds.size (mask.mask &&& pointers)
  let kept := t.homes.mapIdx fun site xs => if (reads[site]?.getD []).isEmpty then [] else xs
  return {homes := kept, reads := some reads}

/-- An interleaved loan can keep one home live after another is
    released. Infer possible homes for each pointer in source order.
    Uses, introductions and call transfers must justify these sets. -/
def Plan.separate (t : Plan) (q : CheckedProc) (resolve : Unit → Machine.Scope) : Plan := Id.run do
  let some rows := t.reads | return t
  unless t.homes.any (· matches _ :: _ :: _) do return t
  let ctx := resolve ()
  let mut roots := Array.replicate ctx.kinds.size []
  for ins in q.code, pc in [:q.code.size] do
    if let .step op .. := ins then
      let prior := {t with origins := roots}
      match op with
      | .call _ _ args _ =>
        let live := rows[pc]?.getD []
        let src := (args.filter live.contains).flatMap fun i => focus prior i (guards t pc)
        for dst in args do
          if (ctx.kind dst).points && !live.contains dst then
            roots := roots.modify dst fun old => (src ++ old).eraseDups
      | _ =>
        if let some dst := Machine.writesSlot op then
          if (ctx.kind dst).points then
            let src := after (inputPins prior pc ctx (Locals.operand op)) op true
            roots := roots.modify dst fun old => (src ++ old).eraseDups
  let local_ := {t with origins := roots}
  let kept := t.homes.mapIdx fun pc pins =>
    pins.filter fun root => (rows[pc]?.getD []).any fun i => decide (allows local_ i root)
  return if kept == t.homes then t else {local_ with homes := kept}

def flow (table : Plan) (pc : Nat) (ins : Instr) (given : Bool → Option Nat := fun _ => none) : Prop :=
  match ins with
  | .jump y => carries table pc y (guards table pc)
  | .step op y n => Locals.free (guards table pc) (Machine.writesSlot op) ∧
      ∀ ok : Bool, carries table pc (if ok then y else n) (after (guards table pc) op ok) (given ok == some ·)
  | _ => True

instance : Decidable (flow tab pc ins given) := by unfold flow; split <;> infer_instance

instance : Decidable (Locals.readable ctx (needs tab pc) src) := by
  cases h : tab.reads
  · exact .isTrue (by cases src <;> simp [Locals.readable,needs,h])
  cases src <;> unfold Locals.readable <;> infer_instance

def exits (code : Array Instr) : List (Bool × Nat) := Analysis.Indexed.filterMapArray code fun pc ins =>
  match ins with | .ret ok => some (ok,pc) | _ => none

/-- Require backing for the pointers the child needs at entry. Each returned
    pointer needed on the selected edge must be live in the child. -/
def receives (ctx : Machine.Scope) (tab child : Plan) (pc y n : Nat) (args : List Argument) (code : Array Instr) :=
  ∀ pair ∈ args.zipIdx, (ctx.kind pair.1.slot).points →
    (needs child 0 pair.2 → needs tab pc pair.1.slot) ∧
    (pair.1.writes → sources tab pc pair.1.slot args ∧ ∀ r ∈ exits code,
      needs tab (if r.1 then y else n) pair.1.slot → needs child r.2 pair.2)

instance : Decidable (receives ctx tab child pc y n args code) := by
  cases h : tab.reads <;> cases h' : child.reads
  · exact .isTrue (by simp [receives,sources,focus,possible,needs,h,h'])
  all_goals unfold receives; infer_instance

def pointer (ctx : Machine.Scope) (i : Nat) := (ctx.kind i).points

/-- A pointer writeback may expose only inherited storage. If every
    protected slot in the callee is a pointer, none can back a
    direct local loan. -/
def available (ctx : Machine.Scope) (pins : List Nat) (plan : List Argument) (callee : Machine.Scope) (tab : Plan) :=
  ∀ a ∈ plan, a.writes → a.slot ∉ pins ∧
    (pointer ctx a.slot → tab.homes.all (fun homes => homes.all (pointer callee)))

instance : Decidable (available ctx pins plan g tab) := by unfold available; infer_instance

end Vive.Core.Native.ObjectC.Group
