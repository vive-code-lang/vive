-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Worker.Execution
import Vive.Core.Native.MappedC.Fields
import Vive.C.Statement
import Vive.Core.Optimize.Elision.Flow
import Vive.Core.Optimize.Variants
import Vive.Core.Check.LoanLiveness.Demand
import Vive.Core.Native.ScalarC.Words

/-!
# Facts available at a mapped worker label

Each fact names an initialized slot and its logical type. We use the
compiler's liveness hints for slots read or returned in this procedure.
Every fact needed at a successor is checked against the actual operation
and incoming facts. The hints themselves carry no authority.
-/
namespace Vive.Core.Native.MappedC.Bodies
open Vive.C.Mapped.Body (Function CType)

def storage (s : Schema) : Logical → Option CType
  | .vector => some .vector
  | .fullOwner | .owner _ => some .owner
  | .excluded _ | .product _ => none
  | .lowWord => some .lowWord
  | .octet => some (.fixed IntDomain.octet.rep)
  | .fixed r => some (.fixed r)
  | .word => some .word
  | .flag => some .flag
  | .host .text => some .text
  | .host (.slice _) => some .sequence
  | .host (.record n) => (s.binding.typeName? n).map CType.object

abbrev Row := List (Nat × Logical)

def select (slots : List Slot) (keep : Slot → Nat → Bool) : Row :=
  slots.zipIdx.filterMap fun (v,i) => if keep v i then (logical v.ty).map (i,·) else none

theorem select_iff {slots : List Slot} {keep : Slot → Nat → Bool} :
    (i,t) ∈ select slots keep ↔ ∃ s, slots[i]? = some s ∧ keep s i ∧ logical s.ty = some t := by
  constructor
  · intro has
    obtain ⟨⟨slot,j⟩,rank,eq⟩ := List.mem_filterMap.mp has
    change (if keep slot j then (logical slot.ty).map (j,·) else none) = some (i,t) at eq
    split at eq <;> try contradiction
    rename_i ok
    obtain ⟨_,ty,same⟩ := Option.map_eq_some'.mp eq
    cases same
    exact ⟨slot,List.mem_zipIdx_iff_getElem?.mp rank,ok,ty⟩
  · rintro ⟨v,rank,ok,ty⟩
    exact List.mem_filterMap.mpr ⟨(v,i),List.mem_zipIdx_iff_getElem?.mpr rank,by simp [ok,ty]⟩

def inputs (p : CheckedProc) := select p.decl.args fun s _ => s.live
def results (p : CheckedProc) (ok : Bool) := select p.decl.args fun s _ => p.decl.liveOnExit ok s

def erase (row : Row) (d : Nat) := row.filter (·.1 != d)
def emit (row : Row) (d : Nat) (t : Logical) := (d,t) :: erase row d

def hasWord (r : Row) : Arg → Prop
  | .lit _ => True
  | .reg i => (i,.word) ∈ r

instance : Decidable (hasWord r x) := by cases x <;> unfold hasWord <;> infer_instance

def hasLength : Logical → Bool
  | .vector | .fullOwner | .host .text | .host (.slice _) => true
  | _ => false

private def needed (graph : Checked) (q : CheckedProc) : Array Nat :=
  let callees := Std.HashMap.ofList (graph.procs.map (fun p => (p.decl.name,p.decl)))
  let slots := q.decl.slots.toArray
  let info := q.code.map fun ins =>
    let used := Check.LoanLiveness.uses callees q.decl slots ins
    match ins with
    | .step op .. =>
      let read := op.foldOperands used.read (fun bits _ _ => bits)
        (fun bits a => match a with | .lit _ => bits | .reg i => bits ||| 1 <<< i)
      {used with read}
    | _ => used
  Check.LoanLiveness.liveBefore (·.canTakeFailure) q.code info #[] #[]

structure Context where
  proc : CheckedProc
  worker : Function
  types : Vive.C.Mapped.Body.Products
  rows : Array Row
  words : ScalarC.Workers.Bounds proc
  bounds : Thunk (Optimizer.Elision.Sites proc .opaque {})

def stored (vs : Vive.C.Mapped.Body.Vars) (i : Nat) (t : Logical) :=
  if t == .word && vs.type? i == some .lowWord then Logical.lowWord else t

/-- The optimizer suggests exclusions. Every incoming edge still has
to establish the additional facts in the destination row. -/
private def caseRows (p : Checked) (q : CheckedProc) (rows : Array Row) : Array Row := Id.run do
  let slots := q.code.foldl (init := []) fun seen ins => match ins with
    | .step (.caseOf i ..) .. => seen.insert i
    | _ => seen
  let mut out := rows
  for i in slots do
    let some n := Optimizer.Variants.alternatives? p.records q i | continue
    let some solved := Optimizer.Variants.solve q i n | continue
    let all := Optimizer.Variants.allTags n
    out := out.mapIdx fun pc row =>
      let mask := solved[pc]?.join.getD all
      if mask == all || !row.any (·.1 == i) then row
      else row ++ (List.range n).filterMap (fun t => if mask.testBit t then none else some (i,.excluded t))
  return out

def Context.prepare (p : Checked) (q : CheckedProc) (w : Function) (types : Vive.C.Mapped.Body.Products) : Context :=
  let reads := needed p q
  let rows := q.code.mapIdx fun pc ins => match ins with
    | .ret ok => results q ok
    | _ => select q.decl.slots fun _ i => reads[pc]!.testBit i
  let rows := if w.blocks.any (fun (_,b) => b matches .extract ..) then caseRows p q rows else rows
  let rows := if w.locals.any (·.ty == .lowWord) then rows.map (List.map (fun (i,t) => (i,stored w.vars i t))) else rows
  let bounds := Thunk.mk fun _ =>
    let omitted := (List.range q.code.size).filter fun pc =>
      w.fetch (C.label pc) matches some (.assign _ (.item ..) _)
    Optimizer.Elision.selectSites q .opaque {} {} omitted.toArray
  ⟨q,w,types,rows,ScalarC.Workers.bounds q,bounds⟩

def Context.row (c : Context) (pc : Nat) := c.rows[pc]?.getD []
def Context.sort (c : Context) (i : Nat) := (c.proc.decl.slots[i]?.bind (logical ∘ (·.ty))).map (stored c.worker.vars i)

def Context.declared (c : Context) (s : Schema) (v : Vive.C.Mapped.Body.Variable) : Bool :=
  match c.sort v.slot,v.ty with
  | some (.product ty),.product _ shape => s.fits c.types.entries (c.types.entries.length+1) ty shape
  | t,ty => t.bind (storage s) == some ty

def Context.layout (c : Context) (s : Schema) :=
  c.proc.decl.args.length = c.worker.params.length ∧
  c.worker.vars.all (c.declared s)

instance : Decidable (Context.layout c s) := by unfold Context.layout; infer_instance

def Context.valid (c : Context) (dst : Nat) (t : Logical) :=
  dst < c.proc.decl.slots.length ∧ c.sort dst = some t

instance : Decidable (Context.valid c d t) := by unfold Context.valid; infer_instance

/-- When C skips a Core transfer, the preceding step must justify
    the value already in the destination. -/
private def Context.ordinary (c : Context) (pc : Nat) :=
  match c.worker.fetch (C.label pc) with
  | none => false
  | some (.jump _) =>
    match c.proc.code[pc]? with
    | some (IR.Instruction.step (Operation.move ..) ..)
    | some (IR.Instruction.step (Operation.pack _ [_]) ..) => false
    | _ => true
  | some _ => true

def Context.active (c : Context) (pc : Nat) :=
  pc < c.proc.code.size ∧ c.ordinary pc

instance : Decidable (Context.active c i) := by unfold Context.active; infer_instance

def Context.labels (c : Context) := (List.range c.proc.code.size).filter c.ordinary

theorem Context.considered {c : Context} (h : c.active i) : i ∈ c.labels :=
  List.mem_filter.mpr ⟨List.mem_range.mpr h.1,h.2⟩

def Context.next (c : Context) (pc : Nat) (supply : Row) :=
  c.active pc ∧ c.row pc ⊆ supply

instance : Decidable (Context.next c d r) := by unfold Context.next; infer_instance

end Vive.Core.Native.MappedC.Bodies
