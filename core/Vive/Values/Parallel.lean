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

private theorem call_results (ok : callNeeds rs known c = .ok d) :
    let wanted := (known.lookup c.name).getD {}
    let label := s!"{c.location}: '{c.name}' requires"
    collectMobile rs (calledDemands (label ++ " mobile type argument") wanted.mobile c.bindings) = .ok d.mobile ∧
    collectScalar (calledDemands (label ++ " scalar type argument") wanted.scalar c.bindings) = .ok d.scalar := by
  let wanted := (known.lookup c.name).getD {}
  let label := s!"{c.location}: '{c.name}' requires"
  dsimp only
  cases moved : collectMobile rs (calledDemands (label ++ " mobile type argument") wanted.mobile c.bindings) with
  | error msg =>
    dsimp only [wanted,label] at moved
    simp [callNeeds,moved,Bind.bind,Except.bind] at ok
  | ok mobile =>
    cases shared : collectScalar (calledDemands (label ++ " scalar type argument") wanted.scalar c.bindings) with
    | error msg =>
      dsimp only [wanted,label] at moved shared
      simp [callNeeds,moved,shared,Bind.bind,Except.bind] at ok
    | ok vars =>
      dsimp only [wanted,label] at moved shared
      simp [callNeeds,moved,shared,Bind.bind,Except.bind,pure,Except.pure] at ok
      subst d
      exact ⟨rfl,rfl⟩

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
    obtain ⟨needed,scalar,_⟩ := required_actual_scalar (call_results valid).2 binding used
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
    have used := required_forwarded_scalar (call_results checked).2 binding child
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

namespace Budget

/-- An update preserves the procedure order and only adds requirements to a row. -/
private abbrev Included (a b : Demands) : Prop :=
  a.mobile.Sublist b.mobile ∧ a.scalar.Sublist b.scalar

private inductive Growing : Requirements → Requirements → Prop
  | nil : Growing [] []
  | cons {name a b before after} : Included a b → Growing before after →
    Growing ((name,a) :: before) ((name,b) :: after)

private theorem lookup_grows (g : Growing earlier later) (key : String) :
    Included ((earlier.lookup key).getD {}) ((later.lookup key).getD {}) := by
  induction g with
  | nil => exact ⟨.slnil, .slnil⟩
  | @cons name a b before after first _ ih =>
    cases h : key == name
    · simpa [List.lookup_cons, h] using ih
    · simpa [List.lookup_cons, h] using first

private theorem filter_grows {a b : α → Bool} (more : ∀ x, a x = true → b x = true) (xs : List α) :
    (xs.filter a).Sublist (xs.filter b) := by
  induction xs with
  | nil => exact .slnil
  | cons x xs ih =>
    cases hx : a x with
    | false =>
      cases hy : b x with
      | false => simpa [List.filter_cons, hx, hy] using ih
      | true => simpa [List.filter_cons, hx, hy] using ih.cons x
    | true =>
      simpa [List.filter_cons, hx, more x hx] using ih.cons₂ x

private theorem projected_grows (h : Included a b) (ps : List String) :
    Included (a.parameters ps) (b.parameters ps) := by
  constructor
  · exact filter_grows (fun _ hx => List.contains_iff_mem.mpr (h.1.subset (List.contains_iff_mem.mp hx))) ps
  · exact filter_grows (fun _ hx => List.contains_iff_mem.mpr (h.2.subset (List.contains_iff_mem.mp hx))) ps

private theorem sites_grow (h : old.Sublist new) (bindings : List (String × Ty)) :
    (calledDemands label old bindings).Sublist (calledDemands label new bindings) := by
  induction bindings with
  | nil => exact .slnil
  | cons arg rest ih =>
    obtain ⟨param,ty⟩ := arg
    by_cases ho : param ∈ old
    · have hn := h.subset ho
      simpa [calledDemands, List.filterMap, List.contains_iff_mem, ho, hn] using ih.cons₂ (label,ty)
    · by_cases hn : param ∈ new
      · simpa [calledDemands, List.filterMap, List.contains_iff_mem, ho, hn] using ih.cons (label,ty)
      · simpa [calledDemands, List.filterMap, List.contains_iff_mem, ho, hn] using ih

private theorem collect_cons {sites : List (String × Ty)} (ok : collectParams params kind ((label,t) :: sites) = .ok value) :
    ∃ first later, params t = some first ∧ collectParams params kind sites = .ok later ∧ value = first ++ later := by
  cases head : params t with
  | none => simp [collectParams, needs, head, Bind.bind, Except.bind] at ok
  | some first =>
    cases tail : collectParams params kind sites with
    | error msg => simp [collectParams, needs, head, tail, Bind.bind, Except.bind] at ok
    | ok later =>
      exact ⟨first,later,rfl,rfl,by simpa [collectParams, needs, head, tail, Bind.bind, Except.bind, pure, Except.pure] using ok.symm⟩

private theorem collect_grows {xs ys : List (String × Ty)} (h : xs.Sublist ys)
    (before : collectParams params kind xs = .ok a) (after : collectParams params kind ys = .ok b) :
    a.Sublist b := by
  induction h generalizing a b with
  | slnil =>
    have ha : [] = a := by simpa [collectParams] using before
    cases ha
    exact List.nil_sublist _
  | cons site _ ih =>
    obtain ⟨label,t⟩ := site
    obtain ⟨first,rest,_,ok,rfl⟩ := collect_cons after
    exact (ih before ok).trans (List.sublist_append_right _ _)
  | cons₂ site _ ih =>
    obtain ⟨label,t⟩ := site
    obtain ⟨first,rest,head,left,rfl⟩ := collect_cons before
    obtain ⟨first',rest',head',right,rfl⟩ := collect_cons after
    have same : first = first' := Option.some.inj (head.symm.trans head')
    subst first'
    exact List.Sublist.append (.refl first) (ih left right)


private theorem call_grows (ordered : Growing before after)
    (old : callNeeds rs before c = .ok a) (new : callNeeds rs after c = .ok b) : Included a b := by
  have h := lookup_grows ordered c.name
  exact ⟨collect_grows (sites_grow h.1 _) (call_results old).1 (call_results new).1,
    collect_grows (sites_grow h.2 _) (call_results old).2 (call_results new).2⟩

private theorem propagate_grows (ordered : Growing before after) (init : Included a b)
    (old : propagate rs before a calls = .ok d) (new : propagate rs after b calls = .ok e) :
    Included d e := by
  induction calls generalizing a b with
  | nil =>
    have hd : a = d := by simpa [propagate] using old
    have he : b = e := by simpa [propagate] using new
    simpa [← hd, ← he] using init
  | cons c tail ih =>
    cases first : callNeeds rs before c with
    | error msg => simp [propagate,first,Bind.bind,Except.bind] at old
    | ok v =>
      cases second : callNeeds rs after c with
      | error msg => simp [propagate,second,Bind.bind,Except.bind] at new
      | ok u =>
        have added := call_grows ordered first second
        exact ih ⟨init.1.append added.1, init.2.append added.2⟩
          (by simpa [propagate,first,Bind.bind,Except.bind] using old)
          (by simpa [propagate,second,Bind.bind,Except.bind] using new)

private theorem propagate_starts (ok : propagate rs known initial calls = .ok d) : Included initial d := by
  induction calls generalizing initial with
  | nil =>
    have same : initial = d := by simpa [propagate] using ok
    subst d
    exact ⟨.refl _,.refl _⟩
  | cons c tail ih =>
    cases first : callNeeds rs known c with
    | error msg => simp [propagate,first,Bind.bind,Except.bind] at ok
    | ok v =>
      have h := ih (by simpa [propagate,first,Bind.bind,Except.bind] using ok)
      exact ⟨(List.sublist_append_left _ _).trans h.1,(List.sublist_append_left _ _).trans h.2⟩

private theorem forwarded_value (ok : forward rs known n = .ok value) :
    ∃ d, propagate rs known n.direct n.calls = .ok d ∧ value = (n.proc.name,d.parameters n.proc.params) := by
  cases h : propagate rs known n.direct n.calls with
  | error msg => simp [forward,h,Bind.bind,Except.bind] at ok
  | ok d => exact ⟨d,rfl,by simpa [forward,h,Bind.bind,Except.bind,pure,Except.pure] using ok.symm⟩

private theorem mapped_cons {f : α → Result β} (ok : (x::xs).mapM f = .ok out) :
    ∃ first rest, f x = .ok first ∧ xs.mapM f = .ok rest ∧ out = first :: rest := by
  cases head : f x with
  | error msg => simp [List.mapM_cons,head,Bind.bind,Except.bind] at ok
  | ok first =>
    cases tail : xs.mapM f with
    | error msg => simp [List.mapM_cons,head,tail,Bind.bind,Except.bind] at ok
    | ok rest => exact ⟨first,rest,rfl,rfl,by simpa [List.mapM_cons,head,tail,Bind.bind,Except.bind,pure,Except.pure] using ok.symm⟩

private theorem step_grows {nodes : List DemandNode} (ordered : Growing before after)
    (old : nodes.mapM (forward rs before) = .ok d) (new : nodes.mapM (forward rs after) = .ok e) :
    Growing d e := by
  induction nodes generalizing d e with
  | nil =>
    have hd : [] = d := Except.ok.inj old
    have he : [] = e := Except.ok.inj new
    simpa [← hd, ← he] using Growing.nil
  | cons n tail ih =>
    obtain ⟨v,rest,one,tail1,rfl⟩ := mapped_cons old
    obtain ⟨u,more,two,tail2,rfl⟩ := mapped_cons new
    obtain ⟨a,ak,rfl⟩ := forwarded_value one
    obtain ⟨b,bk,rfl⟩ := forwarded_value two
    exact .cons (projected_grows (propagate_grows ordered ⟨.refl _,.refl _⟩ ak bk) _) (ih tail1 tail2)

private theorem direct_grows {nodes : List DemandNode} (ok : nodes.mapM (forward rs known) = .ok out) :
    Growing (nodes.map fun n => (n.proc.name,n.direct.parameters n.proc.params)) out := by
  induction nodes generalizing out with
  | nil =>
    have same : [] = out := Except.ok.inj ok
    simpa [← same] using Growing.nil
  | cons n tail ih =>
    obtain ⟨v,rest,one,tail1,rfl⟩ := mapped_cons ok
    obtain ⟨d,valid,rfl⟩ := forwarded_value one
    exact .cons (projected_grows (propagate_starts valid) _) (ih tail1)


private noncomputable def weight (rows : Requirements) : Nat :=
  rows.foldr (fun row total => row.2.mobile.length + row.2.scalar.length + total) 0

private noncomputable def capacity (nodes : List DemandNode) : Nat :=
  nodes.foldr (fun node total => 2 * node.proc.params.length + total) 0

private theorem weight_cons (name : String) (d : Demands) (rows : Requirements) :
    weight ((name,d) :: rows) = d.mobile.length + d.scalar.length + weight rows := rfl

private theorem growth_weight (h : Growing a b) :
    weight a ≤ weight b ∧ (weight a = weight b → a = b) := by
  induction h with
  | nil => simp [weight]
  | @cons name d e before after row _ ih =>
    have hm := row.1.length_le
    have hs := row.2.length_le
    have ht := ih.1
    simp only [weight_cons]
    refine ⟨by omega, fun same => ?_⟩
    have em := row.1.eq_of_length (by omega : d.mobile.length = e.mobile.length)
    have es := row.2.eq_of_length (by omega : d.scalar.length = e.scalar.length)
    have et := ih.2 (by omega : weight before = weight after)
    have ed : d = e := by cases d; cases e; simp_all
    rw [ed,et]

private theorem row_weight (d : Demands) (ps : List String) :
    (d.parameters ps).mobile.length + (d.parameters ps).scalar.length ≤ 2 * ps.length := by
  have hm := List.length_filter_le d.mobile.contains ps
  have hs := List.length_filter_le d.scalar.contains ps
  dsimp [Demands.parameters]
  omega

private theorem step_bound {nodes : List DemandNode}
    (ok : nodes.mapM (forward rs known) = .ok out) : weight out ≤ capacity nodes := by
  induction nodes generalizing out with
  | nil =>
    have h : [] = out := Except.ok.inj ok
    simp [← h,weight,capacity]
  | cons n tail ih =>
    obtain ⟨v,rest,one,tail1,rfl⟩ := mapped_cons ok
    obtain ⟨d,_,rfl⟩ := forwarded_value one
    exact Nat.add_le_add (row_weight d n.proc.params) (ih tail1)

private theorem seed_bound (nodes : List DemandNode) :
    weight (nodes.map fun n => (n.proc.name,n.direct.parameters n.proc.params)) ≤ capacity nodes := by
  induction nodes with
  | nil => simp [weight,capacity]
  | cons n tail ih => exact Nat.add_le_add (row_weight n.direct n.proc.params) ih

/-- Only changing, successful passes occur on the route to the reported error. -/
inductive Passes (step : α → Result α) : α → α → Prop
  | here (s) : Passes step s s
  | next {s t u} : step s = .ok t → t ≠ s → Passes step t u → Passes step s u

private theorem settles {nodes : List DemandNode} {rs : List Record} {current : Requirements}
    (within : weight current ≤ capacity nodes)
    (room : capacity nodes < weight current + fuel)
    (grow : ∀ next, nodes.mapM (forward rs current) = .ok next → Growing current next) :
    let step := fun known => nodes.mapM (forward rs known)
    (∃ final, Disposal.close step fuel current = .ok final ∧ step final = .ok final) ∨
    ∃ failed msg, Passes step current failed ∧ step failed = .error msg ∧
      Disposal.close step fuel current = .error msg := by
  dsimp only
  induction fuel generalizing current with
  | zero => exact False.elim (by omega)
  | succ fuel ih =>
    cases hn : nodes.mapM (forward rs current) with
    | error msg =>
      exact .inr ⟨current,msg,.here _,hn,by simp [Disposal.close,hn]⟩
    | ok next =>
      by_cases eq : next = current
      · subst next
        exact .inl ⟨current,by simp [Disposal.close,hn],hn⟩
      · have inc := grow next hn
        obtain ⟨le,onEqual⟩ := growth_weight inc
        have stricter : weight current < weight next := by
          have ne : weight current ≠ weight next := fun same => eq (onEqual same).symm
          omega
        have left := ih (step_bound hn) (by omega : capacity nodes < weight next + fuel)
          (fun v hv => step_grows inc hn hv)
        rcases left with ⟨final,finished,fixed⟩ | ⟨failed,msg,path,refused,finished⟩
        · exact .inl ⟨final,by simpa [Disposal.close,hn,eq] using finished,fixed⟩
        · exact .inr ⟨failed,msg,.next hn eq path,refused,by simpa [Disposal.close,hn,eq] using finished⟩

private theorem bind_value {action : Result α} {cont : α → Result β}
    (ok : (action >>= cont) = .ok value) : ∃ a, cont a = .ok value := by
  cases action with
  | error msg => cases ok
  | ok a => exact ⟨a,ok⟩

private theorem node_declaration {p : Checked} {excluded : CallRestrictions} {q : CheckedProc} {n : DemandNode}
    (ok : node p excluded q = .ok n) : n.proc = q.decl := by
  delta node at ok
  -- Transport checks its arguments first. Every later route returns the same input declaration.
  by_cases transport : (q.decl.foreignMode == .transport) = true
  all_goals first | (rw [if_pos transport] at ok; obtain ⟨_,ok⟩ := bind_value ok) | rw [if_neg transport] at ok
  all_goals
    iterate 4 obtain ⟨_,ok⟩ := bind_value ok
    exact congrArg DemandNode.proc (Except.ok.inj ok).symm

private theorem checked_capacity {p : Checked} {excluded : CallRestrictions} {procs : List CheckedProc}
    (constructed : procs.mapM (node p excluded) = .ok nodes) (start : Nat) :
    procs.foldl (fun count q => count + 2 * q.decl.params.length) start = start + capacity nodes := by
  induction procs generalizing nodes start with
  | nil =>
    have same : [] = nodes := Except.ok.inj constructed
    simp [← same,capacity]
  | cons q rest ih =>
    obtain ⟨n,ns,one,tail,rfl⟩ := mapped_cons constructed
    change rest.foldl _ (start + 2 * q.decl.params.length) = start + (2 * n.proc.params.length + capacity ns)
    rw [ih tail, node_declaration one]
    omega

/-- On the actual checked procedure list, the budget used by `check` allows every changing
    pass and a final equality check. Any returned error comes from a reached checking pass. -/
theorem checked_budget {p : Checked} {excluded : CallRestrictions} {nodes : List DemandNode}
    (constructed : p.procs.mapM (node p excluded) = .ok nodes) :
    let seed := nodes.map fun n => (n.proc.name,n.direct.parameters n.proc.params)
    let size := p.procs.foldl (fun count q => count + 2 * q.decl.params.length) 1
    let step := fun known => nodes.mapM (forward p.records known)
    (∃ final, Disposal.close step size seed = .ok final ∧ step final = .ok final) ∨
    ∃ failed msg, Passes step seed failed ∧ step failed = .error msg ∧
      Disposal.close step size seed = .error msg := by
  dsimp only
  apply settles (seed_bound nodes)
  · rw [checked_capacity constructed 1]
    omega
  · intro next success
    exact direct_grows success

private theorem collect_weaker {xs ys : List (String × Ty)} (h : xs.Sublist ys)
    (valid : collectParams params kind ys = .ok b) :
    ∃ a, collectParams params kind xs = .ok a ∧ a.Sublist b := by
  induction h generalizing b with
  | slnil =>
    have e : [] = b := by simpa [collectParams] using valid
    exact ⟨[],rfl,e ▸ .slnil⟩
  | cons site _ ih =>
    obtain ⟨label,t⟩ := site
    obtain ⟨head,tail,_,rest,rfl⟩ := collect_cons valid
    obtain ⟨a,ok,ordered⟩ := ih rest
    exact ⟨a,ok,ordered.trans (List.sublist_append_right _ _)⟩
  | cons₂ site _ ih =>
    obtain ⟨label,t⟩ := site
    obtain ⟨head,tail,headOk,rest,rfl⟩ := collect_cons valid
    obtain ⟨a,ok,ordered⟩ := ih rest
    exact ⟨head ++ a,by simp [collectParams,needs,headOk,ok,Bind.bind,Except.bind,pure,Except.pure],
      List.Sublist.append (.refl head) ordered⟩

private theorem call_weaker (ordered : Growing lower upper) (valid : callNeeds rs upper c = .ok high) :
    ∃ low, callNeeds rs lower c = .ok low ∧ Included low high := by
  have named := lookup_grows ordered c.name
  obtain ⟨m,mobile,hm⟩ := collect_weaker (sites_grow named.1 _) (call_results valid).1
  obtain ⟨s,scalar,hs⟩ := collect_weaker (sites_grow named.2 _) (call_results valid).2
  exact ⟨⟨m,s⟩,by simp [callNeeds,collectMobile,collectScalar,mobile,scalar,Bind.bind,Except.bind,pure,Except.pure],hm,hs⟩

private theorem propagate_weaker (ordered : Growing lower upper) (initial : Included a b)
    (valid : propagate rs upper b calls = .ok high) :
    ∃ low, propagate rs lower a calls = .ok low ∧ Included low high := by
  induction calls generalizing a b with
  | nil =>
    have e : b = high := by simpa [propagate] using valid
    exact ⟨a,rfl,e ▸ initial⟩
  | cons c rest ih =>
    cases h : callNeeds rs upper c with
    | error msg => simp [propagate,h,Bind.bind,Except.bind] at valid
    | ok d =>
      obtain ⟨v,ok,sub⟩ := call_weaker ordered h
      obtain ⟨low,tail,within⟩ := ih (a := ⟨a.mobile ++ v.mobile, a.scalar ++ v.scalar⟩)
        ⟨initial.1.append sub.1,initial.2.append sub.2⟩
        (by simpa [propagate,h,Bind.bind,Except.bind] using valid)
      exact ⟨low,by simpa [propagate,ok,Bind.bind,Except.bind] using tail,within⟩

private theorem step_weaker {nodes : List DemandNode} (ordered : Growing lower upper)
    (valid : nodes.mapM (forward rs upper) = .ok high) :
    ∃ low, nodes.mapM (forward rs lower) = .ok low ∧ Growing low high := by
  induction nodes generalizing high with
  | nil =>
    have e : [] = high := Except.ok.inj valid
    exact ⟨[],rfl,e ▸ .nil⟩
  | cons n ns ih =>
    obtain ⟨v,vs,one,tail,rfl⟩ := mapped_cons valid
    obtain ⟨d,hd,rfl⟩ := forwarded_value one
    obtain ⟨z,hz,less⟩ := propagate_weaker ordered ⟨.refl _,.refl _⟩ hd
    obtain ⟨zs,hs,rest⟩ := ih tail
    have first : forward rs lower n = .ok (n.proc.name,z.parameters n.proc.params) := by
      simp [forward,hz,Bind.bind,Except.bind,pure,Except.pure]
    exact ⟨_ :: zs,by simp [List.mapM_cons,first,hs,Bind.bind,Except.bind,pure,Except.pure],
      .cons (projected_grows less _) rest⟩

private theorem passes_under {nodes : List DemandNode} {rs : List Record} {current upper later : Requirements}
    (valid : nodes.mapM (forward rs upper) = .ok upper) (under : Growing current upper)
    (path : Passes (fun known => nodes.mapM (forward rs known)) current later) : Growing later upper := by
  induction path with
  | here => exact under
  | next pass _ _ ih =>
    obtain ⟨next,ok,ordered⟩ := step_weaker under valid
    have same := Except.ok.inj (ok.symm.trans pass)
    exact ih (same ▸ ordered)

private theorem close_under {nodes : List DemandNode} {rs : List Record} {current upper final : Requirements}
    (valid : nodes.mapM (forward rs upper) = .ok upper) (under : Growing current upper)
    (done : Disposal.close (fun known => nodes.mapM (forward rs known)) fuel current = .ok final) :
    Growing final upper := by
  induction fuel generalizing current with
  | zero => simp [Disposal.close] at done
  | succ fuel ih =>
    obtain ⟨next,pass,ordered⟩ := step_weaker under valid
    by_cases eq : next = current
    · have same : current = final := by simpa [Disposal.close,pass,eq] using done
      exact same ▸ under
    · exact ih ordered (by simpa [Disposal.close,pass,eq] using done)

/-- If any table satisfies the actual checking pass, inference returns a fixed point.
    For each procedure name, every inferred mobile or scalar parameter occurs in every solution. -/
theorem principal_requirements {p : Checked} {excluded : CallRestrictions} {nodes : List DemandNode}
    (constructed : p.procs.mapM (node p excluded) = .ok nodes)
    (satisfying : nodes.mapM (forward p.records upper) = .ok upper) :
    let seed := nodes.map fun n => (n.proc.name,n.direct.parameters n.proc.params)
    let size := p.procs.foldl (fun count q => count + 2 * q.decl.params.length) 1
    let step := fun known => nodes.mapM (forward p.records known)
    ∃ final, Disposal.close step size seed = .ok final ∧ step final = .ok final ∧
      ∀ other, step other = .ok other → ∀ name,
        ((final.lookup name).getD {}).mobile.Sublist ((other.lookup name).getD {}).mobile ∧
        ((final.lookup name).getD {}).scalar.Sublist ((other.lookup name).getD {}).scalar := by
  dsimp only
  rcases checked_budget constructed with ⟨final,done,fixed⟩ | ⟨failed,msg,path,refused,_⟩
  · refine ⟨final,done,fixed,fun other accepted name => ?_⟩
    exact lookup_grows (close_under accepted (direct_grows accepted) done) name
  · have under := passes_under satisfying (direct_grows satisfying) path
    obtain ⟨_,ok,_⟩ := step_weaker under satisfying
    cases refused.symm.trans ok

/-- A recorded graph passes inference precisely when its two requirement equations have a solution. -/
theorem admits_iff_solution {p : Checked} {excluded : CallRestrictions} {nodes : List DemandNode}
    (constructed : p.procs.mapM (node p excluded) = .ok nodes) :
    let seed := nodes.map fun n => (n.proc.name,n.direct.parameters n.proc.params)
    let size := p.procs.foldl (fun count q => count + 2 * q.decl.params.length) 1
    let step := fun known => nodes.mapM (forward p.records known)
    (∃ final, Disposal.close step size seed = .ok final) ↔ (∃ assignment, step assignment = .ok assignment) := by
  dsimp only
  constructor
  · rintro ⟨final,accepted⟩
    exact ⟨final,Disposal.close_fixed accepted⟩
  · rintro ⟨assignment,satisfies⟩
    obtain ⟨final,accepted,_,_⟩ := principal_requirements constructed satisfies
    exact ⟨final,accepted⟩

end Budget

end Vive.Values.Parallel
