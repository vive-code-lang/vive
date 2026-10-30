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

private structure Demands where
  mobile : List String := []
  scalar : List String := []
  deriving DecidableEq, Inhabited

private def Demands.parameters (d : Demands) (parameters : List String) : Demands :=
  ⟨parameters.filter d.mobile.contains, parameters.filter d.scalar.contains⟩

private structure DemandNode where
  proc : Proc
  direct : Demands
  calls : List DemandCall

/-- An open element must become a plain scalar at each concrete call. -/
def scalarParams : Ty → Option (List String)
  | .word | .fp _ => some []
  | .var name => some [name]
  | _ => none

/-- The current closed admission covers a word or an IEEE scalar at either precision. -/
theorem resolved_scalar_forms (accepted : scalarParams t = some []) :
    t = .word ∨ ∃ precision, t = .fp precision := by
  cases t <;> simp_all [scalarParams, Ty.isScalar]

/-- These are exactly the closed element types admitted for joined shared readers. -/
theorem closed_scalar_forms (t : Ty) : scalarParams t = some [] ↔
    t = .word ∨ t = .fp .binary32 ∨ t = .fp .binary64 := by
  constructor
  · intro accepted
    rcases resolved_scalar_forms accepted with h | ⟨p, h⟩
    · exact Or.inl h
    · cases p with
      | binary32 => exact Or.inr (Or.inl h)
      | binary64 => exact Or.inr (Or.inr h)
  · rintro (rfl | rfl | rfl) <;> rfl

/-- An accepted nonvariable element has exactly the scalar representation used at a join. -/
theorem concrete_scalar (accepted : scalarParams t = some params) (concrete : ∀ n, t ≠ .var n) :
    t.isScalar = true := by
  cases t <;> simp_all [scalarParams, Ty.isScalar]

private def needs (params : Ty → Option (List String)) (kind label : String) (t : Ty) : Result (List String) :=
  (params t).elim (.error s!"{label} '{t.spelling}' is not {kind}") .ok

/-- Ordinary calls transmit the requirements of their used parameters only. -/
def calledDemands (label : String) (wanted : List String) (bindings : List (String × Ty)) : List (String × Ty) :=
  bindings.filterMap fun (param,t) => if wanted.contains param then some (label,t) else none

private def collectParams (params : Ty → Option (List String)) (kind : String) : List (String × Ty) → Result (List String)
  | [] => .ok []
  | (label,t) :: rest => do return (← needs params kind label t) ++ (← collectParams params kind rest)

private theorem collected_params (accepted : collectParams params kind sites = .ok permitted) (selected : (label,t) ∈ sites) :
    ∃ needed, params t = some needed ∧ ∀ n ∈ needed, n ∈ permitted := by
  induction sites generalizing permitted with
  | nil => simp at selected
  | cons site rest ih =>
    obtain ⟨loc,ty⟩ := site
    cases head : params ty with
    | none => simp [collectParams, needs, head, bind, Except.bind] at accepted
    | some first =>
      cases tail : collectParams params kind rest with
      | error msg => simp [collectParams, needs, head, tail, bind, Except.bind] at accepted
      | ok later =>
        have same : first ++ later = permitted := by
          simpa [collectParams, needs, head, tail, bind, Except.bind, pure, Except.pure] using accepted
        subst permitted
        rcases List.mem_cons.mp selected with here | there
        · cases here
          exact ⟨first, head, fun _ hn => List.mem_append.mpr (.inl hn)⟩
        · obtain ⟨more, valid, included⟩ := ih tail there
          exact ⟨more, valid, fun _ hn => List.mem_append.mpr (.inr (included _ hn))⟩

def collectMobile (rs : List Record) := collectParams (mobileParams rs) "mobile"

def collectScalar := collectParams scalarParams "scalar"

theorem collected_mobile (accepted : collectMobile rs sites = .ok permitted) (selected : (label,t) ∈ sites) :
    ∃ needed, mobileParams rs t = some needed ∧ ∀ n ∈ needed, n ∈ permitted :=
  collected_params accepted selected

/-- Every used actual has a mobile representation under precisely the type-parameter
    obligations retained by the real call-graph pass. Unused phantom arguments need no permission. -/
theorem required_actual_mobile (accepted : collectMobile rs (calledDemands label wanted bindings) = .ok permitted)
    (arg : (param,t) ∈ bindings) (used : param ∈ wanted) :
    ∃ needed, mobileParams rs t = some needed ∧ ∀ n ∈ needed, n ∈ permitted := by
  apply collected_mobile accepted (label := label)
  exact List.mem_filterMap.mpr ⟨(param,t), arg, by simp [List.contains_iff_mem, used]⟩

/-- The same call-graph pass transmits a joined reader's scalar requirement. -/
theorem required_actual_scalar
    (accepted : collectScalar (calledDemands label wanted bindings) = .ok permitted)
    (arg : (param,t) ∈ bindings) (used : param ∈ wanted) :
    ∃ needed, scalarParams t = some needed ∧ ∀ n ∈ needed, n ∈ permitted := by
  apply collected_params accepted (label := label)
  exact List.mem_filterMap.mpr ⟨(param,t), arg, by simp [List.contains_iff_mem, used]⟩

/-- A concrete caller of a generic joined reader can supply only a plain scalar. -/
theorem required_concrete_scalar (accepted : collectScalar (calledDemands label wanted bindings) = .ok permitted)
    (arg : (param,t) ∈ bindings) (used : param ∈ wanted) (concrete : ∀ n, t ≠ .var n) :
    t.isScalar = true := by
  obtain ⟨_,valid,_⟩ := required_actual_scalar accepted arg used
  exact concrete_scalar valid concrete

/-- Forwarding through an open caller keeps the obligation on its actual type parameter. -/
theorem required_forwarded_scalar (accepted : collectScalar (calledDemands label wanted bindings) = .ok permitted)
    (arg : (param,.var name) ∈ bindings) (used : param ∈ wanted) : name ∈ permitted := by
  obtain ⟨needed,valid,retained⟩ := required_actual_scalar accepted arg used
  have singleton : needed = [name] := by simpa [scalarParams] using valid.symm
  exact retained name (by simp [singleton])

/-- A scalar cell has no mutable interior or custody to transfer through a shared view. -/
private def joinedBorrow : Ty → Option (List String)
  | .ref element | .slice element => scalarParams element
  | t => if t.isHostView then some [] else none

private def node (p : Checked) (excluded : CallRestrictions) (q : CheckedProc) : Result DemandNode := do
  let mut mobile := []
  let mut scalar := []
  if q.decl.foreignMode == .transport then
    for a in q.decl.args do
      if let .buf t := a.ty then
        mobile := mobile ++ (← needs (mobileParams p.records) "mobile" s!"{q.decl.location}: transported element" t)
  for pc in gates q do
    let location := (q.decl.body[pc]?.map (·.location)).getD q.decl.location
    let s ← (site q pc).mapError fun message => s!"{location}: {message}"
    for arm in [s.left,s.right] do
      (checkWorker p excluded arm).mapError fun message => s!"{location}: {message}"
      for i in arm.slots do
        let some a := q.decl.slots[i]? | throw "parallel slot outside caller frame"
        -- Only incoming views borrow the enclosing frame until both workers join.
        if i < q.decl.args.length && a.live then
          if let some params := joinedBorrow a.ty then
            scalar := scalar ++ params
            continue
        mobile := mobile ++ (← needs (mobileParams p.records) "mobile" s!"{location}: parallel slot '{a.name}' of type" a.ty)
  let mut calls := []
  for (ins,pc) in ← q.reachable do
    if let .step (.call name types ..) .. := ins then
      if !types.isEmpty then
        let some child := p.findProc? name | throw s!"unknown procedure '{name}'"
        calls := ⟨q.decl.body[pc]!.location, name, child.decl.params.zip types⟩ :: calls
  return ⟨q.decl, ⟨mobile.eraseDups, scalar.eraseDups⟩, calls.reverse⟩

private abbrev Requirements := List (String × Demands)

private def callNeeds (rs : List Record) (known : Requirements) (c : DemandCall) : Result Demands := do
  let wanted := (known.lookup c.name).getD {}
  let label := s!"{c.location}: '{c.name}' requires"
  let mobile ← collectMobile rs (calledDemands (label ++ " mobile type argument") wanted.mobile c.bindings)
  let scalar ← collectScalar (calledDemands (label ++ " scalar type argument") wanted.scalar c.bindings)
  return ⟨mobile, scalar⟩

private def propagate (rs : List Record) (known : Requirements) (required : Demands) : List DemandCall → Result Demands
  | [] => .ok required
  | c :: rest => do
    let d ← callNeeds rs known c
    propagate rs known ⟨required.mobile ++ d.mobile, required.scalar ++ d.scalar⟩ rest

private def forward (rs : List Record) (known : Requirements) (n : DemandNode) : Result (String × Demands) := do
  let required ← propagate rs known n.direct n.calls
  return (n.proc.name, required.parameters n.proc.params)

private theorem call_scalar_result (ok : callNeeds rs known c = .ok d) :
    collectScalar (calledDemands (s!"{c.location}: '{c.name}' requires" ++ " scalar type argument")
      ((known.lookup c.name).getD {}).scalar c.bindings) = .ok d.scalar := by
  let wanted := (known.lookup c.name).getD {}
  let label := s!"{c.location}: '{c.name}' requires"
  cases moved : collectMobile rs (calledDemands (label ++ " mobile type argument") wanted.mobile c.bindings) with
  | error msg =>
    dsimp only [wanted, label] at moved
    simp [callNeeds, moved, Bind.bind, Except.bind] at ok
  | ok mobile =>
    cases shared : collectScalar (calledDemands (label ++ " scalar type argument") wanted.scalar c.bindings) with
    | error msg =>
      dsimp only [wanted, label] at moved shared
      simp [callNeeds, moved, shared, Bind.bind, Except.bind] at ok
    | ok vars =>
      dsimp only [wanted, label] at moved shared
      simp [callNeeds, moved, shared, Bind.bind, Except.bind, pure, Except.pure] at ok
      subst d
      rfl

private theorem propagated_scalars (accepted : propagate rs known initial calls = .ok final) :
    (∀ name ∈ initial.scalar, name ∈ final.scalar) ∧
    ∀ c ∈ calls, ∃ d, callNeeds rs known c = .ok d ∧ ∀ name ∈ d.scalar, name ∈ final.scalar := by
  induction calls generalizing initial with
  | nil =>
    have eq : initial = final := by simpa [propagate] using accepted
    simp [eq]
  | cons c cs ih =>
    cases step : callNeeds rs known c with
    | error msg => simp [propagate, step, Bind.bind, Except.bind] at accepted
    | ok d =>
      obtain ⟨retained, later⟩ := ih (by simpa [propagate, step, Bind.bind, Except.bind] using accepted)
      refine ⟨fun name h => retained name (List.mem_append.mpr (.inl h)), ?_⟩
      intro call mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact ⟨d, step, fun name h => retained name (List.mem_append.mpr (.inr h))⟩
      · exact later call tail

private theorem selected_map {nodes : List α} {f : α → Result β} {values : List β}
    (accepted : nodes.mapM f = .ok values) (member : n ∈ nodes) :
    ∃ value, f n = .ok value := by
  induction nodes generalizing values with
  | nil => simp at member
  | cons first tail ih =>
    cases step : f first with
    | error msg => simp [List.mapM_cons, step, Bind.bind, Except.bind] at accepted
    | ok value =>
      rcases List.mem_cons.mp member with rfl | later
      · exact ⟨value,step⟩
      · cases rest : tail.mapM f with
        | error msg => simp [List.mapM_cons, step, rest, Bind.bind, Except.bind] at accepted
        | ok vs => exact ih rest later

private theorem fixed_argument_params {nodes : List DemandNode} {rs : List Record} {seed final : Requirements}
    (settled : Disposal.close (fun known => nodes.mapM (forward rs known)) fuel seed = .ok final)
    (caller : n ∈ nodes) (called : c ∈ n.calls) (binding : (formal,t) ∈ c.bindings)
    (used : formal ∈ ((final.lookup c.name).getD {}).scalar) : ∃ needed, scalarParams t = some needed := by
  have closed := Disposal.close_fixed (step := fun known => nodes.mapM (forward rs known)) settled
  obtain ⟨_,checked⟩ := selected_map (f := forward rs final) closed caller
  cases step : propagate rs final n.direct n.calls with
  | error msg => simp [forward, step, Bind.bind, Except.bind] at checked
  | ok d =>
    obtain ⟨added,valid,_⟩ := (propagated_scalars step).2 c called
    obtain ⟨needed,scalar,_⟩ := required_actual_scalar (call_scalar_result valid) binding used
    exact ⟨needed,scalar⟩

/-- At the fixed point returned by the checker, every concrete caller satisfies each
    scalar requirement of its callee. This includes edges within recursive components. -/
theorem fixed_call_scalar {nodes : List DemandNode} {rs : List Record} {seed final : Requirements}
    {fuel : Nat} {n : DemandNode} {c : DemandCall} {param : String} {t : Ty}
    (settled : Disposal.close (fun known => nodes.mapM (forward rs known)) fuel seed = .ok final)
    (caller : n ∈ nodes) (called : c ∈ n.calls) (binding : (param,t) ∈ c.bindings)
    (used : param ∈ ((final.lookup c.name).getD {}).scalar) (concrete : ∀ name, t ≠ .var name) :
    t.isScalar = true := by
  obtain ⟨_,scalar⟩ := fixed_argument_params settled caller called binding used
  exact concrete_scalar scalar concrete

/-- A name lookup in the pass result selects the requirements of the same procedure
    as the first source node with that name. -/
private theorem forwarded_lookup {nodes : List DemandNode} {values : Requirements}
    (accepted : nodes.mapM (forward rs known) = .ok values)
    (selected : nodes.find? (fun x => x.proc.name == key) = some n) :
    ∃ d, propagate rs known n.direct n.calls = .ok d ∧
      values.lookup key = some (d.parameters n.proc.params) := by
  induction nodes generalizing values with
  | nil => simp at selected
  | cons head tail ih =>
    cases visit : propagate rs known head.direct head.calls with
    | error msg => simp [List.mapM_cons, forward, visit, Bind.bind, Except.bind] at accepted
    | ok d =>
      cases rest : tail.mapM (forward rs known) with
      | error msg => simp [List.mapM_cons, forward, visit, rest, Bind.bind, Except.bind, pure, Except.pure] at accepted
      | ok ds =>
        have out : (head.proc.name, d.parameters head.proc.params) :: ds = values := by
          simpa [List.mapM_cons, forward, visit, rest, Bind.bind, Except.bind, pure, Except.pure] using accepted
        subst values
        by_cases same : head.proc.name = key
        · have heq : head = n := by simpa [List.find?_cons, same] using selected
          subst n
          exact ⟨d, visit, by simp [same]⟩
        · have later : tail.find? (fun x => x.proc.name == key) = some n := by
            simpa [List.find?_cons, same] using selected
          obtain ⟨d',valid,found⟩ := ih rest later
          have ne : (key == head.proc.name) = false := beq_eq_false_iff_ne.mpr (Ne.symm same)
          exact ⟨d', valid, by simpa [List.lookup_cons, ne] using found⟩

/-- A declared scalar demand can begin at a direct use or arrive from an ordinary call
    forwarding the procedure's own type parameter. The path is finite even if an edge is recursive. -/
inductive ScalarPath (nodes : List DemandNode) : String → String → Prop
  | direct {n : DemandNode} {name : String}
    (selected : nodes.find? (fun x => x.proc.name == n.proc.name) = some n)
    (declared : name ∈ n.proc.params) (used : name ∈ n.direct.scalar) :
    ScalarPath nodes n.proc.name name
  | forward {n : DemandNode} {c : DemandCall} {formal name : String}
    (selected : nodes.find? (fun x => x.proc.name == n.proc.name) = some n)
    (declared : name ∈ n.proc.params) (call : c ∈ n.calls)
    (binding : (formal, .var name) ∈ c.bindings) (child : ScalarPath nodes c.name formal) :
    ScalarPath nodes n.proc.name name

/-- A direct joined demand survives every ordinary forwarding edge on its path in the
    actual fixed point. No final demand membership is assumed. -/
theorem fixed_scalar_path {nodes : List DemandNode} {rs : List Record} {seed final : Requirements}
    (settled : Disposal.close (fun known => nodes.mapM (forward rs known)) fuel seed = .ok final)
    (path : ScalarPath nodes procName param) : param ∈ ((final.lookup procName).getD {}).scalar := by
  have closed := Disposal.close_fixed (step := fun known => nodes.mapM (forward rs known)) settled
  induction path with
  | direct selected declared used =>
    obtain ⟨d,accepted,found⟩ := forwarded_lookup closed selected
    rw [found]
    apply List.mem_filter.mpr
    exact ⟨declared, List.contains_iff_mem.mpr ((propagated_scalars accepted).1 _ used)⟩
  | forward selected declared call binding _ child =>
    obtain ⟨d,accepted,found⟩ := forwarded_lookup closed selected
    obtain ⟨added,checked,kept⟩ := (propagated_scalars accepted).2 _ call
    have used := required_forwarded_scalar (call_scalar_result checked) binding child
    rw [found]
    apply List.mem_filter.mpr
    exact ⟨declared, List.contains_iff_mem.mpr (kept _ used)⟩

/-- A concrete call into such a path can instantiate its element only with a word or an
    IEEE scalar, regardless of how many generic forwarding calls separate it from the reader. -/
theorem fixed_path_concrete_form {nodes : List DemandNode} {rs : List Record} {seed final : Requirements}
    (settled : Disposal.close (fun known => nodes.mapM (forward rs known)) fuel seed = .ok final)
    (caller : n ∈ nodes) (called : c ∈ n.calls) (binding : (formal,t) ∈ c.bindings)
    (path : ScalarPath nodes c.name formal) (concrete : ∀ name, t ≠ .var name) :
    t = .word ∨ ∃ precision, t = .fp precision := by
  obtain ⟨_,scalar⟩ := fixed_argument_params settled caller called binding (fixed_scalar_path settled path)
  apply resolved_scalar_forms
  cases t <;> simp_all [scalarParams]

/-- An octet binding on a grounded generic joined-reader path cannot pass the solver. -/
theorem fixed_path_octet_refused {nodes : List DemandNode} {rs : List Record} {seed final : Requirements}
    (settled : Disposal.close (fun known => nodes.mapM (forward rs known)) fuel seed = .ok final)
    (caller : n ∈ nodes) (called : c ∈ n.calls) (binding : (formal, Ty.octet) ∈ c.bindings)
    (path : ScalarPath nodes c.name formal) : False := by
  obtain h | ⟨_, h⟩ := fixed_path_concrete_form settled caller called binding path (by intro name; simp)
  · cases h
  · cases h

/-- A custody transfer requires a mobile actual. A joined shared reference or slice
    requires a scalar element. Ordinary calls propagate the requirements they use. -/
def check (p : Checked) (instances : List ProcInstance := []) : Result Unit := do
  unless p.procs.any (fun q => hasGate q || q.decl.foreignMode == .transport) do return ()
  let excluded ← p.callRestrictions instances true
  let nodes ← p.procs.mapM (node p excluded)
  if nodes.all (fun n => n.direct.mobile.isEmpty && n.direct.scalar.isEmpty) then return ()
  let size := p.procs.foldl (fun n q => n + 2 * q.decl.params.length) 1
  let seed := nodes.map fun n => (n.proc.name, n.direct.parameters n.proc.params)
  discard <| Disposal.close (fun known => nodes.mapM (forward p.records known)) size seed

end Vive.Values.Parallel
