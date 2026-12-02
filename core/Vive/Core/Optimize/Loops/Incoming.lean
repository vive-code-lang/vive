-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Difference.Plan
import Vive.Core.Optimize.Inputs

namespace Vive.Core.Loops

abbrev Extents := List (Nat × Nat)
abbrev ExtentIndex := Std.HashMap String Extents

namespace Incoming

def meet (a b : Extents) : Extents :=
  a.filterMap fun (i,n) => (b.lookup i).map fun m => (i,min n m)

def extend (known : Extents) (i bytes : Nat) : Extents :=
  if bytes ≤ (known.lookup i).getD 0 then known
  else (i,bytes) :: known.filter (fun entry => entry.1 != i)

def field (kept : List Nat) : Op → Option (Nat × Nat)
  | .byteLoad _ i (.lit at_) fmt | .byteStore i (.lit at_) _ fmt =>
    if kept.contains i then some (i,at_.toNat + fmt.bytes) else none
  | _ => none

def next (p : CheckedProc) (kept : List Nat) (pc : Nat) (before : Extents) : List (Nat × Extents) :=
  match p.code[pc]? with
  | some (.jump dst) => [(dst,before)]
  | some (.step op yes no) =>
    [(yes,(field kept op).elim before fun (i,n) => extend before i n),(no,before)]
  | _ => []

/-- A checked field establishes a prefix only on success. A join
    retains only the smaller prefix common to every incoming path. -/
def observed (p : CheckedProc) (kept : List Nat) : Array (Option Extents) :=
  if p.code.any (fun | .step op .. => (field kept op).isSome | _ => false)
  then (Analysis.forward p.code.size [] meet (next p kept)).getD #[] else #[]

def floors (p : CheckedProc) : GapPlan.Plan p :=
  let uses := p.code.toList.zipIdx.flatMap fun (ins,pc) => match ins with
    | .step (.call _ _ _ ws) .. => ws.filterMap fun w => match w.count with
      | .reg j => some (GapPlan.Demand.mk pc (.word j) .zero 1)
      | .lit _ => none
    | _ => []
  GapPlan.analyze p uses.toArray

def large (bounds : Thunk (GapPlan.Plan p)) (pc size : Nat) : Arg → Bool
  | .lit n => size ≤ n.toNat
  | .reg i => bounds.get.proveGap pc (.word i) .zero size

inductive Basis where
  | proved | forwarded (callerSlot : Nat) | missing

/-- The prepared descriptor belongs to the last window for this position.
    Requiring every matching window to fit also covers repeated positions. -/
def basis (minima : Thunk (Array (Option Extents))) (bounds : Thunk (GapPlan.Plan p))
    (pc : Nat) (args : List Nat) (ws : List CallWindow) (i size : Nat) : Basis :=
  match args[i]? with
  | none => .missing
  | some view =>
    if ws.any (·.position == i) then
      if ws.all (fun w => w.position != i || large bounds pc size w.count) then .proved else .missing
    else if ((minima.get[pc]?.join.getD []).lookup view).any (size ≤ ·) then .proved
    else .forwarded view

def Basis.holds (row : Extents) (size : Nat) : Basis → Bool
  | .proved => true
  | .forwarded view => (row.lookup view).any (size ≤ ·)
  | .missing => false

def caller (inputs : InputPlan) (rows : ExtentIndex) (p : CheckedProc) : Bool :=
  let current := rows.getD p.decl.name []
  let kept := inputs.getD p.decl.name []
  let minima := Thunk.mk fun _ => observed p kept
  let bounds := Thunk.mk fun _ => floors p
  current.all (fun (i,_) => kept.contains i) &&
    (List.range p.code.size).all fun pc =>
      match p.code[pc]? with
      | some (.step (.call callee _ args windows) ..) =>
        (rows.getD callee []).all fun (i,n) => (basis minima bounds pc args windows i n).holds current n
      | _ => true

def roots (graph : Checked) (root : String) :=
  root :: (graph.residentEdits.map (·.2.target) ++ graph.procs.filterMap fun p => p.decl.callback.map (·.1))

def closed (graph : Checked) (root : String) (inputs : InputPlan) (rows : ExtentIndex) :=
  (roots graph root).all (fun n => (rows.getD n []).isEmpty) && graph.procs.all (caller inputs rows)

/-- Remove a failed candidate and the positions forwarded from it.
    Independent workers keep their own evidence. -/
private def reduce (graph : Checked) (root : String) (inputs : InputPlan) (proposed : ExtentIndex) :
    ExtentIndex := Id.run do
  let entries := Std.HashSet.ofList (roots graph root)
  let mut needs : Std.HashMap FormalPlan.Edge (List FormalPlan.Edge) := {}
  for (name,row) in proposed do
    unless entries.contains name do
      for (slot,_) in row do
        if (inputs.getD name []).contains slot then needs := needs.insert (name,slot) []
  for p in graph.procs do
    let name := p.decl.name
    let minima := Thunk.mk fun _ => observed p (inputs.getD name [])
    let bounds := Thunk.mk fun _ => floors p
    for h : pc in [:p.code.size] do
      let .step (.call callee _ args windows) .. := p.code[pc] | continue
      for (i,size) in proposed.getD callee [] do
        let key := (callee,i)
        let some prior := needs[key]? | continue
        let candidate := basis minima bounds pc args windows i size
        if !candidate.holds (proposed.getD name []) size then needs := needs.erase key
        else if let .forwarded view := candidate then
          needs := needs.insert key ((name,view) :: prior)
  let rules := proposed.toList.map fun (name,row) =>
    (name,row.filterMap fun (i,_) => (needs[(name,i)]?).map (i,·))
  let verified := FormalPlan.index (FormalPlan.solve rules)
  return proposed.map fun name row => row.filter fun (i,_) => (verified.getD name []).contains i

end Incoming

/-- A closed proposal needs no dependency graph. A partial solution
    goes through the same final call-site check before anyone uses it. -/
def validateExtents (graph : Checked) (root : String) (inputs : InputPlan) (proposed : ExtentIndex) :=
  if proposed.isEmpty then {} else
  if Incoming.closed graph root inputs proposed then proposed else
  let subset := Incoming.reduce graph root inputs proposed
  if Incoming.closed graph root inputs subset then subset else {}

theorem validated_extents (graph : Checked) (root : String) (inputs : InputPlan) (proposed : ExtentIndex) :
    let rows := validateExtents graph root inputs proposed
    rows = {} ∨ Incoming.closed graph root inputs rows := by
  simp only [validateExtents]
  split
  · exact .inl rfl
  · split
    · exact .inr (by assumption)
    · split
      · exact .inr (by assumption)
      · exact .inl rfl

end Vive.Core.Loops
