-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Elision.Rule
import Vive.Core.CallFrame
import Std.Data.TreeMap.Basic

namespace Vive.Core.Optimizer.Elision

/-- A payload store cannot change an address observation. Other instructions
    use the same per-exit frame solver as whole-value preservation. -/
def addressOp : Op → Op
  | .store _ i v => .cmp .eq i v
  | op => op

def addressInstr : Instr → Instr
  | .step op yes no => .step (addressOp op) yes no
  | instr => instr

def addressBodies (lookup : CallFrame.Bodies) : CallFrame.Bodies :=
  fun name => (lookup name).map (·.map addressInstr)

def addressKept (plan : CallFrame.Plan) (i : Nat) (ok : Bool) (op : Op) :=
  CallFrame.keeps plan i ok (addressOp op)

structure Frames where
  retained : InputPlan
  payload : Thunk CallFrame.Plan

def Frames.opaque : Frames := ⟨{},Thunk.mk fun _ => {}⟩

def Frames.prepare (lookup : CallFrame.Bodies) (inputs : InputPlan) (p : CheckedProc) : Frames :=
  ⟨inputs,Thunk.mk fun _ =>
    let missing := p.code.toList.flatMap fun
      | .step (.call name _ args _) .. =>
        let changed := inputs.writes name args
        args.zipIdx.filterMap fun (i,j) => if changed.contains i then some (name,j) else none
      | _ => []
    CallFrame.inferFrom (addressBodies lookup) missing⟩

def writes (inputs : Frames) (op : Op) (ok : Bool) : Option (List Nat) :=
  match op with
  | .call name _ args _ => some ((inputs.retained.writes name args).filter
      fun i => !addressKept inputs.payload.get i ok op)
  | .store .. | .choice => some []
  | .bank (.copy d ..) => some [d]
  | _ => ScalarInputs.written ok op

abbrev Row := List Form

def Row.entails (row : Row) (g : Form) :=
  g.obvious || row.any (fun f => f.offset ≤ g.offset && f.terms == g.terms)

/-- A stride suggested by the loop scheduler affects which combination
    is tried. Every multiplier must still work on the original edge. -/
def Rule.factors (r : Rule) (g : Form) (hints : List Nat) : List Nat :=
  let basis := if r.after.terms.isEmpty then r.before else r.after
  let cancel := basis.terms.filterMap fun (x,k) =>
    let n := (g.coeff x / k).toNat
    if n == 0 then none else some n
  -- To show y ≥ c from x ≥ d with d ≥ c, ask for
  -- y - x ≥ c - d. The two lower bounds need not share a variable.
  let transfer := match g.terms,r.before.terms with
    | [(_,a)],[(_,b)] => r.after.terms.isEmpty && a == b && a > 0 &&
        g.offset < 0 && r.before.offset ≤ g.offset
    | _,_ => false
  (cancel ++ (if transfer then 1 :: hints else hints)).eraseDups

structure Edge where
  writes : Option (List Nat)
  delayed : Thunk (List Rule)

@[inline] def Edge.rules (e : Edge) := e.delayed.get

@[simp] theorem Edge.rules_mk (writes : Option (List Nat)) (f : Unit → List Rule) :
    (Edge.mk writes (Thunk.mk f)).rules = f () := rfl

def Edge.ofOp (len : Nat) (inputs : Frames) (op : Op) (ok : Bool) : Edge :=
  ⟨Elision.writes inputs op ok,Thunk.mk fun _ => Rule.instruction len op ok⟩

def edges (len : Nat) (inputs : Frames) : Instr → List (Nat × Edge)
  | .jump dst => [(dst,⟨some [],Thunk.mk fun _ => []⟩)]
  | .step op yes no => [(yes,.ofOp len inputs op true),(no,.ofOp len inputs op false)]
  | _ => []

def Edge.alternatives (e : Edge) (g : Form) (hints : List Nat) : List Row :=
  match e.writes with
  | none => []
  | some slots =>
    let reduced := e.rules.flatMap fun r => (r.factors g hints).filterMap (r.reduce g slots)
    if g.untouched slots then reduced ++ [[g]] else reduced

abbrev Rows := Std.TreeMap Nat Row
abbrev Hints := Std.HashMap Nat (List Nat)

/-- Unguarded workers start at PC zero. A guarded copy starts after its
    gate and can use those premises only inside that copy. -/
structure Scope where
  start : Nat := 0
  entry : Row := []
  member : Nat → Bool := fun _ => true

/-- Validate all predecessor obligations using only checked frame code.
    A cyclic argument is legitimate only if every entering edge establishes
    it and every backedge preserves it. -/
def closed (p : CheckedProc) (inputs : Frames) (scope : Scope) (hints : Hints) (rows : Rows) :=
  let len := p.decl.slots.length
  (rows.getD scope.start []).all scope.entry.entails &&
    (List.range p.code.size).all fun pc => !scope.member pc ||
      (edges len inputs p.code[pc]!).all fun (dst,e) => !scope.member dst ||
        (rows.getD dst []).all fun g => (e.alternatives g (hints.getD pc [])).any fun needs =>
          needs.all (rows.getD pc []).entails

structure Certificate (p : CheckedProc) (inputs : Frames) (scope : Scope) where
  rows : Rows
  checked : ∃ hints, closed p inputs scope hints rows

def Certificate.admits (proof : Certificate p inputs scope) (pc : Nat) (a : Access) :=
  (proof.rows.getD pc []).entails (.fits a)

private structure Search where
  scope : Scope
  hints : Hints
  incoming : Array (List (Nat × Edge))
  headers : Std.HashSet Nat

private def search (p : CheckedProc) (inputs : Frames) (scope : Scope) (hints : Hints) : Search := Id.run do
  let mut incoming := Array.replicate p.code.size []
  let mut headers : Std.HashSet Nat := {}
  let len := p.decl.slots.length
  for h : pc in [:p.code.size] do
    unless scope.member pc do continue
    for (dst,e) in edges len inputs p.code[pc] do
      if scope.member dst then
        incoming := incoming.modify dst ((pc,e) :: ·)
        if dst ≤ pc then headers := headers.insert dst
  -- At a join, try a shortest path from the scope entry before exploring
  -- longer paths and loop backedges. Keep all predecessor obligations.
  let mut queue := #[scope.start]
  let mut visited := (Array.replicate p.code.size false).set! scope.start true
  for i in [:p.code.size] do
    if i == queue.size then break
    let pc := queue[i]!
    for dst in p.code[pc]!.successors do
      unless scope.member dst && !visited[dst]! do continue
      visited := visited.set! dst true
      queue := queue.push dst
      incoming := incoming.modify dst fun edges =>
        let (first,rest) := edges.partition (·.1 == pc)
        first ++ rest
  return ⟨scope,hints,incoming,headers⟩

/-- Failed searches share an antichain by program counter and linear
    part. If we could not establish an inequality, trying a stronger
    offset on the same path cannot justify the weaker one. Keep only
    the weakest missed offset. Positive evidence always takes priority. -/
private abbrev Misses := Std.TreeMap (Nat × Terms) Int

private partial def derive (c : Search) (active : List (Nat × List Variable)) (rows : Rows)
    (pc : Nat) (goal : Form) : StateM Misses (Option Rows) := do
  let known := rows.getD pc []
  if known.entails goal then return some rows
  if pc == c.scope.start && !c.scope.entry.entails goal then return none
  let key := (pc,goal.terms)
  if ((← get)[key]?).any (goal.offset ≤ ·) then return none
  let mut active := active
  if c.headers.contains pc then
    let header := (pc,goal.terms.map Prod.fst)
    if active.contains header then return none
    active := header :: active
  let mut found := rows.insert pc (goal :: known)
  for (src,edge) in c.incoming[pc]! do
    let mut result := none
    for needs in edge.alternatives goal (c.hints.getD src []) do
      let mut trial := some found
      for g in needs do
        let some prior := trial | break
        trial ← derive c active prior src g
      if trial.isSome then
        result := trial
        break
    let some next := result | do
      modify (·.insert key goal.offset)
      return none
    found := next
  return some found

def verify (p : CheckedProc) (inputs : Frames) (scope : Scope) (hints : Hints)
    (rows : Rows) : Option (Certificate p inputs scope) :=
  if rows.isEmpty then some ⟨{},hints,by simp [closed]⟩
  else if ok : closed p inputs scope hints rows then some ⟨rows,hints,ok⟩ else none

def establish (p : CheckedProc) (inputs : Frames) (scope : Scope) (hints : Hints)
    (pcs : Array Nat) (goal : Instr → Option Form := fun i => (Access.atInstr i).map Form.fits) :
    Option (Certificate p inputs scope) := do
  guard (!pcs.isEmpty)
  let c := search p inputs scope hints
  let mut rows : Rows := {}
  let mut misses := {}
  for pc in pcs do
    if let some g := p.code[pc]?.bind goal then
      let (found,failed) := (derive c [] rows pc g).run misses
      if let some more := found then
        rows := more
        misses := {}
      else misses := failed
  verify p inputs scope hints rows

/-- Keep only the approved PCs in the executable plan. The derivation
    concerns the final code, independent of SSA, loop detection and
    proposed effect summaries. Its rows are discarded after verification. -/
structure Sites (p : CheckedProc) (frames : Frames) (scope : Scope := {}) where
  pcs : Std.HashSet Nat := {}
  checked : ∀ pc a, pcs.contains pc = true → p.code[pc]?.bind Access.atInstr = some a →
    ∃ c : Certificate p frames scope, c.admits pc a := by simp

def selectSites (p : CheckedProc) (frames : Frames) (scope : Scope) (hints : Hints)
    (claims : Array Nat) : Sites p frames scope :=
  match establish p frames scope hints claims with
  | none => {}
  | some c =>
    let pcs := claims.toList.filter fun pc => (p.code[pc]?.bind Access.atInstr).any (c.admits pc)
    ⟨.ofList pcs,fun pc a hit atPC => by
      have member : pc ∈ pcs := by simpa using hit
      exact ⟨c,by simpa [atPC] using (List.mem_filter.mp member).2⟩⟩


/-- Facts established on every external edge to a loop can differ from
    the values at its backedges. The supporting table still closes on
    the entire graph, so earlier exits and later re-entry are covered. -/
def external (p : CheckedProc) (head : Nat) (inside : Std.HashSet Nat) (facts : Row) (rows : Rows) :=
  (head != 0 || facts.all Form.obvious) &&
    (List.range p.code.size).all fun pc => inside.contains pc ||
      (edges p.decl.slots.length .opaque p.code[pc]!).all fun (dst,e) => dst != head ||
        facts.all fun g => (e.alternatives g []).any fun needs => needs.all (rows.getD pc []).entails

def AtEntry (p : CheckedProc) (head : Nat) (inside : Std.HashSet Nat) (facts : Row) : Prop :=
  facts.all Form.obvious ∨ ∃ c : Certificate p .opaque {}, external p head inside facts c.rows

private def entryRows (p : CheckedProc) (head : Nat) (inside : Std.HashSet Nat) (facts : Row) : Option Rows := do
  let c := search p .opaque {} {}
  let mut rows : Rows := {}
  for (src,e) in c.incoming[head]! do
    if inside.contains src then continue
    for g in facts do
      rows ← (e.alternatives g []).findSome? fun needs =>
        needs.foldlM (fun found h => (derive c [] found src h).run' {}) rows
  return rows

def verifyEntry (p : CheckedProc) (head : Nat) (inside : Std.HashSet Nat) (facts : Row) :
    Option (PLift (AtEntry p head inside facts)) := do
  if all : facts.all Form.obvious then return ⟨.inl all⟩
  let rows ← entryRows p head inside facts
  let c ← verify p .opaque {} {} rows
  if h : external p head inside facts c.rows then some ⟨.inr ⟨c,h⟩⟩ else none

end Vive.Core.Optimizer.Elision
