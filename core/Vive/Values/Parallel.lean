-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Values.Disposal

namespace Vive.Values.Parallel

structure Arm where
  name : String
  slots : List Nat
  types : List Ty := []

structure Site where
  gate : Nat
  left : Arm
  right : Arm
  leftPC : Nat
  rightYes : Nat
  rightNo : Nat
  both : Nat
  leftOnly : Nat
  rightOnly : Nat
  neither : Nat
  unstarted : Nat
  separate : (left.slots ++ right.slots).Nodup

def Site.inside (s : Site) (pc : Nat) : Bool :=
  pc == s.leftPC || pc == s.rightYes || pc == s.rightNo

def Site.continuation (s : Site) (left right : Bool) : Nat :=
  if left then (if right then s.both else s.leftOnly) else (if right then s.rightOnly else s.neither)

private def callAt (q : CheckedProc) (pc : Nat) : Result (String × List Ty × List Nat × Nat × Nat) := do
  let some (.step (.call name types slots []) yes no) := q.code[pc]?
    | throw "parallel workers must be named procedures with whole, exclusive arguments"
  return (name, types, slots, yes, no)

/-- Read the ordinary call checker’s four worker exit edges and the separate dispatch edge. -/
def site (q : CheckedProc) (pc : Nat) : Result Site := do
  let some (.step .joinStart leftPC unstarted) := q.code[pc]? | throw "expected parallel dispatch"
  let (left, ls, xs, ry, rn) ← callAt q leftPC
  let (right, ts, ys, both, leftOnly) ← callAt q ry
  let (again, us, zs, rightOnly, neither) ← callAt q rn
  unless right == again && ts == us && ys == zs do throw "parallel exits disagree on the right worker"
  unless [pc, leftPC, ry, rn].Nodup do throw "parallel dispatch overlaps a worker entry"
  if [leftPC, ry, rn].contains 0 then throw "parallel worker call overlaps procedure entry"
  let s : Site ← if h : (xs ++ ys).Nodup then
    pure ⟨pc, ⟨left, xs, ls⟩, ⟨right, ys, ts⟩, leftPC, ry, rn, both, leftOnly, rightOnly, neither, unstarted, h⟩
    else throw "parallel workers require disjoint actual slots"
  if [both,leftOnly,rightOnly,neither,unstarted].any s.inside then throw "parallel exit reenters a private worker call"
  for (ins, i) in q.code.toList.zipIdx do
    if i != pc && i != leftPC && (ins.mapEdges () (fun _ _ => ())).any (fun edge => s.inside edge.1) then
      throw "parallel worker call has an outside predecessor"
  return s

/-- Variables collect the obligations of generic callers. A concrete opaque or unmarked sealed
    field blocks transit; marker-only phantom arguments carry no runtime value to move. -/
def mobileParams (rs : List Record) (ty : Ty) : Option (List String) :=
  ty.collectParams fun
    | .word | .octet | .fp _ | .owner => some (.done [])
    | .var name => some (.done [name])
    | .buf t | .slots t => some (.element t)
    | .named name args => do
      let r ← rs.find? (·.name == name)
      guard <| (r.mobile || (!r.isPrivate && !r.isResource)) && !r.isHostOwned &&
        r.anchor.isNone && r.pairedFields.isNone
      return .fields (r.fieldsAt args)
    | _ => none

def hasGate (q : CheckedProc) : Bool := q.code.any fun
  | .step .joinStart .. => true
  | _ => false

def gates (q : CheckedProc) : List Nat := if !hasGate q then [] else
  q.code.toList.zipIdx.filterMap fun (ins,pc) => match ins with
    | .step .joinStart .. => some pc
    | _ => none

private def checkWorker (p : Checked) (excluded : CallRestrictions) (arm : Arm) : Result Unit := do
  unless (p.findProc? arm.name).isSome do throw s!"unknown parallel worker '{arm.name}'"
  if excluded.contains arm.name arm.types then
    throw s!"parallel worker '{arm.name}' can fault or reach a foreign provider without the threadsafe contract"

private structure DemandCall where
  location : String
  name : String
  bindings : List (String × Ty)

private structure DemandNode where
  proc : Proc
  direct : List String
  calls : List DemandCall

private def needs (rs : List Record) (label : String) (t : Ty) : Result (List String) :=
  (mobileParams rs t).elim (.error s!"{label} '{t.spelling}' is not mobile") .ok

/-- Ordinary calls transmit the requirements of their used parameters only. -/
def calledDemands (label : String) (wanted : List String) (bindings : List (String × Ty)) : List (String × Ty) :=
  bindings.filterMap fun (param,t) => if wanted.contains param then some (label,t) else none

def collectMobile (rs : List Record) : List (String × Ty) → Result (List String)
  | [] => .ok []
  | (label,t) :: rest => do return (← needs rs label t) ++ (← collectMobile rs rest)

theorem collected_mobile (accepted : collectMobile rs sites = .ok permitted) (selected : (label,t) ∈ sites) :
    ∃ needed, mobileParams rs t = some needed ∧ ∀ n ∈ needed, n ∈ permitted := by
  induction sites generalizing permitted with
  | nil => simp at selected
  | cons site rest ih =>
    obtain ⟨loc,ty⟩ := site
    cases head : mobileParams rs ty with
    | none => simp [collectMobile, needs, head, bind, Except.bind] at accepted
    | some first =>
      cases tail : collectMobile rs rest with
      | error msg => simp [collectMobile, needs, head, tail, bind, Except.bind] at accepted
      | ok later =>
        have same : first ++ later = permitted := by
          simpa [collectMobile, needs, head, tail, bind, Except.bind, pure, Except.pure] using accepted
        subst permitted
        rcases List.mem_cons.mp selected with here | there
        · cases here
          exact ⟨first, head, fun _ hn => List.mem_append.mpr (.inl hn)⟩
        · obtain ⟨more, valid, included⟩ := ih tail there
          exact ⟨more, valid, fun _ hn => List.mem_append.mpr (.inr (included _ hn))⟩

/-- Every used actual has a mobile representation under precisely the type-parameter
    obligations retained by the real call-graph pass. Unused phantom arguments need no permission. -/
theorem required_actual_mobile (accepted : collectMobile rs (calledDemands label wanted bindings) = .ok permitted)
    (arg : (param,t) ∈ bindings) (used : param ∈ wanted) :
    ∃ needed, mobileParams rs t = some needed ∧ ∀ n ∈ needed, n ∈ permitted := by
  apply collected_mobile accepted (label := label)
  exact List.mem_filterMap.mpr ⟨(param,t), arg, by simp [List.contains_iff_mem, used]⟩

/-- Incoming joined readers admit the element types covered by the scalar-view rules. -/
def joinedScalarElement : Ty → Bool
  | .word | .fp _ => true
  | _ => false

theorem joinedScalarElement_iff (t : Ty) : joinedScalarElement t = true ↔
    t = .word ∨ t = .fp .binary32 ∨ t = .fp .binary64 := by
  cases t <;> simp [joinedScalarElement] <;> rename_i p <;> cases p <;> simp

private def joinedBorrow : Ty → Bool
  | .ref element | .slice element => joinedScalarElement element
  | t => t.isHostView

private def node (p : Checked) (excluded : CallRestrictions) (q : CheckedProc) : Result DemandNode := do
  let mut direct := []
  if q.decl.foreignMode == .transport then
    for a in q.decl.args do
      if let .buf t := a.ty then
        direct := direct ++ (← needs p.records s!"{q.decl.location}: transported element" t)
  for pc in gates q do
    let location := (q.decl.body[pc]?.map (·.location)).getD q.decl.location
    let s ← (site q pc).mapError fun message => s!"{location}: {message}"
    for arm in [s.left,s.right] do
      (checkWorker p excluded arm).mapError fun message => s!"{location}: {message}"
      for i in arm.slots do
        let some a := q.decl.slots[i]? | throw "parallel slot outside caller frame"
        -- Only incoming views borrow the enclosing frame until both workers join.
        if i < q.decl.args.length && a.live && joinedBorrow a.ty then continue
        direct := direct ++ (← needs p.records s!"{location}: parallel slot '{a.name}' of type" a.ty)
  let mut calls := []
  for (ins,pc) in ← q.reachable do
    if let .step (.call name types ..) .. := ins then
      if !types.isEmpty then
        let some child := p.findProc? name | throw s!"unknown procedure '{name}'"
        calls := ⟨q.decl.body[pc]!.location, name, child.decl.params.zip types⟩ :: calls
  return ⟨q.decl, direct.eraseDups, calls.reverse⟩

private abbrev Requirements := List (String × List String)

private def forward (rs : List Record) (known : Requirements) (n : DemandNode) : Result (String × List String) := do
  let mut required := n.direct
  for c in n.calls do
    let wanted := (known.lookup c.name).getD []
    let label := s!"{c.location}: '{c.name}' requires mobile type argument"
    required := required ++ (← collectMobile rs (calledDemands label wanted c.bindings))
  return (n.proc.name, n.proc.params.filter required.contains)

/-- A mobility requirement is introduced at each worker capture and at each parametric transport
    boundary, even in a purely synchronous caller. Ordinary calls propagate only those requirements. -/
def check (p : Checked) (instances : List ProcInstance := []) : Result Unit := do
  unless p.procs.any (fun q => hasGate q || q.decl.foreignMode == .transport) do return ()
  let excluded ← p.callRestrictions instances true
  let nodes ← p.procs.mapM (node p excluded)
  if nodes.all (·.direct.isEmpty) then return ()
  let size := p.procs.foldl (fun n q => n + q.decl.params.length) 1
  let seed := nodes.map fun n => (n.proc.name, n.proc.params.filter n.direct.contains)
  discard <| Disposal.close (fun known => nodes.mapM (forward p.records known)) size seed

end Vive.Values.Parallel
