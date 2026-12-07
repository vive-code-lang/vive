-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Residence
import Vive.Compiler.Correspondence.Continuations

/-! Follow a returned field from its actual through the rest of the
    caller. Each position in the analysis pairs a physical instruction
    with the depth of the product currently holding the named value.
    Reaching a published exit requires the enclosing root to hold it. -/
namespace Vive.Compiler.Correspondence.Framed.Residence
open Core Reference Analysis.Reachable
open Frame.Order (Performs Physical Continuation)

structure Track where
  script : Frame.Script
  proc : CheckedProc
  place : Place
  leaf : Nat

namespace Track
variable {h : Track}

def published (h : Track) (ok : Bool) :=
  h.proc.decl.args[h.place.base]?.any (h.proc.decl.liveOnExit ok)

def productRoot : Op → Option Nat
  | .pack dst _ | .unpack dst _ => some dst
  | _ => none

/-- A potential overwrite must be a source action or a partition
    of the selected value itself. A transfer across its enclosing
    records preserves it. -/
abbrev Touches (h : Track) (depth : Nat) (op : Op) :=
  Frame.Homes.stable op (h.place.slotAt depth) = false ∧
  (Frame.Order.transfer h.script op = false ∨ productRoot op = some h.leaf)

def exits (h : Track) : Instr → List (Nat × Nat)
  | .step (.call _ _ args _) y n =>
    if args.contains h.leaf then [(y,h.place.route.length),(n,h.place.route.length)] else []
  | _ => []

def starts (h : Track) := h.proc.code.toList.flatMap h.exits

inductive Allows (h : Track) (k : Nat) : Option Instr → List (Nat × Nat) → Prop
  | vacant : Allows h k none []
  | fault : Allows h k (some .fault) []
  | halt (ready : h.published ok = true → k = 0) : Allows h k (some (.ret ok)) []
  | jump : Allows h k (some (.jump j)) [(j,k)]
  | step (advance : h.place.Motion h.proc.decl.slots.length op k j) :
      Allows h k (some (.step op y n)) [(y,j),(n,j)]
  | replace (use_ : h.Touches k op) : Allows h k (some (.step op y n)) []

private def inspect (h : Track) (k : Nat) (ins : Option Instr) : Result {ns // h.Allows k ins ns} :=
  match ins with
  | none => .ok ⟨_,.vacant⟩
  | some .fault => .ok ⟨_,.fault⟩
  | some (.ret ok) =>
    if valid : h.published ok = true → k = 0 then .ok ⟨_,.halt valid⟩
    else .error "published product is missing a returned field"
  | some (.jump _) => .ok ⟨_,.jump⟩
  | some (.step op ..) =>
    match got : h.place.motion h.proc.decl.slots.length k op with
    | some a => .ok ⟨_,.step a.property⟩
    | none =>
      if use_ : Frame.Order.transfer h.script op = false ∨ productRoot op = some h.leaf then
        .ok ⟨_,.replace ⟨Place.blocked got,use_⟩⟩
      else .error "product transfer cannot preserve the returned field"

def edges (h : Track) (node : Nat × Nat) :=
  (inspect h node.2 h.proc.code[node.1]?).map Subtype.val

abbrev Reaches (h : Track) (pc depth : Nat) := Reach h.starts h.edges (pc,depth)

theorem initial {pc : Nat} (call : h.proc.code[pc]? = some (.step (.call name ts args windows) yes no))
    (arg : h.leaf ∈ args) (result : Bool) : h.Reaches (if result then yes else no) h.place.route.length := by
  apply Reach.root
  apply List.mem_flatMap.mpr
  refine ⟨_,List.mem_of_getElem? (show h.proc.code.toList[pc]? = some _ by simpa using call),?_⟩
  cases result <;> simp [exits,arg]

def Valid (h : Track) := ∀ pc depth, h.Reaches pc depth →
  ∃ ns, h.Allows depth h.proc.code[pc]? ns ∧ ∀ x ∈ ns, h.Reaches x.1 x.2

def check (h : Track) : Result (PLift h.Valid) :=
  match scan : reachableFromRoots h.starts h.edges with
  | .error e => .error e
  | .ok all => .ok ⟨by
    intro pc depth passed
    obtain ⟨_,exactly,closed⟩ := reachableFromRoots_exact scan
    obtain ⟨ns,step,_⟩ := closed _ ((exactly _).mpr passed)
    have successors : ∀ x ∈ ns, h.Reaches x.1 x.2 := fun _ member => .step passed step member
    obtain ⟨row,_,eq⟩ := Result.bind_ok step
    exact ⟨ns,Except.ok.inj eq ▸ row.property,successors⟩⟩

abbrev Held (h : Track) (pc : Nat) (s : Slots) (value : Reference.Value) :=
  ∃ depth, h.Reaches pc depth ∧ h.place.Visible depth s value

def Interrupted (h : Track) (g : Checked) (policy : RunPolicy) (value : Reference.Value)
    (first : Nat) (s : Slots) (log : List Frame.Order.Event) (last : Nat) (t : Slots) (events : List Frame.Order.Event) :=
  ∃ pc depth x prefix_ op sample ok z y n, Continuation g h.proc policy first s log pc x prefix_ ∧
    h.Reaches pc depth ∧ h.place.Visible depth x value ∧ h.Touches depth op ∧
    h.proc.code[pc]? = some (.step op y n) ∧ Performs g h.proc.decl policy x op sample ok z ∧
    Continuation g h.proc policy (if ok then y else n) z (prefix_ ++ [sample]) last t events

private theorem width (path : Continuation g q policy pc input_ before last out events) : out.size = input_.size := by
  induction path with
  | here => rfl
  | next prev step ih =>
    cases step with
    | jump | stay => exact ih
    | act _ ran | localTransfer _ ran => exact ran.size.trans ih

theorem Valid.proceeds (valid : h.Valid) (seen : h.Held pc input_ value) (size : input_.size = h.proc.decl.slots.length)
    (path : Continuation g h.proc policy pc input_ before last out events) :
    h.Held last out value ∨ h.Interrupted g policy value pc input_ before last out events := by
  induction path with
  | here => exact .inl seen
  | next past next ih =>
    rcases ih with ⟨depth,at_,ready⟩ | ⟨pos,d,x,log,op,e,s,z,a,b,start,vis,has,inter,ins,ran,end_⟩
    · obtain ⟨ns,choice,check_⟩ := valid _ _ at_
      cases next with
      | stay => exact .inl ⟨_,at_,ready⟩
      | jump hit =>
        rw [hit] at choice
        cases choice
        exact .inl ⟨_,check_ _ (.head _),ready⟩
      | localTransfer ok _ => contradiction
      | @act op y n a e ok b l hit ran =>
        rw [hit] at choice
        cases choice with
        | step move =>
          have held := move.move ((width past).trans size) ran ready
          by_cases h : ok = true
          · rw [if_pos h]; exact .inl ⟨_,check_ _ (.head _),held⟩
          · rw [if_neg h]; exact .inl ⟨_,check_ _ (.tail _ (.head _)),held⟩
        | replace conflict => exact .inr ⟨_,_,_,_,_,_,_,_,_,_,past,at_,ready,conflict,hit,ran,.here⟩
    · exact .inr ⟨_,_,_,_,_,_,_,_,_,_,start,vis,has,inter,ins,ran,end_.next next⟩

theorem Valid.published (valid : h.Valid) (path : h.Held pc state value)
    (ret : h.proc.code[pc]? = some (.ret ok)) (output : h.published ok = true) :
    h.place.Visible 0 state value := by
  obtain ⟨i,seen,held⟩ := path
  obtain ⟨ns,policy,_⟩ := valid _ _ seen
  rw [ret] at policy
  cases policy with | halt rule => rwa [rule output] at held

theorem Valid.returned {origin : Nat} {status : Bool} (valid : h.Valid) (call : h.proc.code[origin]? = some (.step (.call name ts args windows) yes no))
    (pass : h.leaf ∈ args) (route : FieldLoan.Opened p h.place.base keys h.place.route h.leaf)
    (reply : liveAt input_ h.leaf = .ok value) (size : input_.size = h.proc.decl.slots.length)
    (path : Continuation g h.proc policy (if status then yes else no) input_ before last out events)
    (ret : h.proc.code[last]? = some (.ret ok)) (output : h.published ok = true) :
    (∃ record, liveAt out h.place.base = .ok record ∧ FieldLoan.Selects p.context.linked.records
        (ValueInputs.bodyScope p.script.frame).layoutSite (FieldLoan.typeOf p h.place.base) keys record value) ∨
      h.Interrupted g policy value (if status then yes else no) input_ before last out events := by
  rcases valid.proceeds ⟨_,initial call pass status,Place.atLeaf route reply⟩ size path with kept|changed
  · exact .inl (Place.atRoot route (valid.published kept ret output))
  · exact .inr changed

end Track
end Vive.Compiler.Correspondence.Framed.Residence
