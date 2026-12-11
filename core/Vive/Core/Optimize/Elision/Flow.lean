-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Elision.Rule
import Vive.Core.Optimize.Inputs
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

/-- Trial values that vary independently at the indicated input. -/
private structure Sample where
  input : Nat
  left : UInt64
  right : UInt64
  nearby : UInt64

/-- Stay strictly on one side of a literal where the comparison cannot
    change. Use that side only when the opposite outcome exits. -/
private def Sample.restrict (s : Sample) (k : UInt64) (allowed : UInt64 → Bool) : Option Sample :=
  if s.left < k && allowed s.left then some { s with right := min s.right (k-1) }
  else if s.right > k && allowed s.right then some { s with left := max s.left (k+1) }
  else none

private def Sample.varies (s : Sample) := s.left != s.right || s.left != s.nearby

/-- Compose the same input trials through a pure binary expression. Held
    operands may come from any input. Two varying operands must agree on
    which input moves. -/
@[inline] private def Sample.binary? (read : Nat → Option Sample) (fn : Bin) (dst : Nat)
    (a b : Arg) : Option Sample := do
  let operand : Arg → Option Sample
    | .lit k => some ⟨dst,k,k,k⟩
    | .reg i => read i
  let x ← operand a
  let y ← operand b
  if x.input != y.input && x.varies && y.varies then none else
    return ⟨if x.varies then x.input else y.input, fn.eval x.left y.left,
      fn.eval x.right y.right, fn.eval x.nearby y.nearby⟩

private def sampleAt? (graph : SSA.Graph) (free results : Array (Option Sample))
    (pc i : Nat) : Option Sample := do
  if let some s := free[i]?.join then return s
  let .result site _ true ← graph.valueAt? pc i | none
  results[site]?.join

private structure Trials where
  word? : Nat → Nat → Option Sample := fun _ _ => none
  /-- First indexed use of each input in breadth-first order, with the
      owner and a trial extent covering the preceding accesses. -/
  first : Array (Option (Nat × Nat × Nat)) := #[]

private def samples (p : CheckedProc) (order : Array Nat) : Trials := Id.run do
  let fixed := p.graph.fixedInputs
  let mut sizes := fixed.map fun v => if v then some 0 else none
  let mut free := fixed.mapIdx fun i f => if f then some (Sample.mk i 0 0xffffffffffffffff 1) else none
  let mut caps := #[]
  let mut pairs := #[]
  let mut uses := Array.replicate fixed.size 0
  let mut depends := Array.replicate p.code.size false
  for h : pc in [:p.code.size] do
    if let .step (.bin _ _ (.reg i) (.reg j)) .. := p.code[pc] then
      if i != j && fixed[i]?.getD false && fixed[j]?.getD false then
        uses := (uses.modify i (·+1)).modify j (·+1)
        pairs := pairs.push (i,j)
    let .step (.cmp cmp a b) y n := p.code[pc] | continue
    let otherExits (ok : Bool) := p.code[if ok then n else y]! matches .ret _
    if let (.reg i,.reg j) := (a,b) then
      if cmp != .eq && otherExits true && fixed[i]?.getD false && fixed[j]?.getD false then
        caps := caps.push (cmp,i,j)
        continue
    for operand in [a,b] do
      let .reg i := operand | continue
      -- Retain the full search on unknown or coupled operands.
      unless fixed[i]?.getD false do
        let some (.result site _ true) := p.graph.valueAt? pc i | return {}
        match p.code[site]! with
        | .step (.len _ s) .. =>
          let limit := match a,b with
            | .lit k,_ | _,.lit k => some (k.toNat+1)
            | _,_ => none
          sizes := sizes.modify s fun old => old.bind fun n => limit.map (max n)
        | _ => depends := depends.set! site true
        continue
      free := free.modify i fun sample => sample.bind fun s =>
        match a,b with
        | .reg _,.lit k => s.restrict k fun v => otherExits (cmp.eval v k)
        | .lit k,.reg _ => s.restrict k fun v => otherExits (cmp.eval k v)
        | _,_ => none
  -- Follow only the SSA dependencies of computed tests. For a merge or
  -- a reordered dependency retain the full search.
  for i in [:depends.size] do
    let site := depends.size - (i+1)
    if !depends[site]! then continue
    for (v,_) in p.graph.sites[site]!.homes do
      match v with
      | .input i =>
        free := free.setIfInBounds i none
        sizes := sizes.setIfInBounds i none
      | .result prev .. =>
        if prev ≥ site then return {}
        depends := depends.set! prev true
      | .param .. => return {}
      | _ => pure ()
  -- Freeze a common upper bound without imposing an order on its users.
  for (cmp,i,j) in caps do
    let some x := free[i]?.join | return {}
    let some y := free[j]?.join | return {}
    unless cmp.eval x.left y.right do return {}
    let high := if cmp == .lt then y.right - 1 else y.right
    free := free.set! i (some {x with right := min x.right high})
    free := free.set! j (some {y with left := y.right})
  -- Hold the more frequently shared operand fixed on either side.
  for (i,j) in pairs do
    let held := if uses[i]! > uses[j]! then i else j
    free := free.modify held (·.map fun s => {s with right := s.left})
  -- The adjacent trial can still vary when wrapping maps the endpoints
  -- to the same value or reverses their order.
  free := free.map (·.map fun s =>
    {s with nearby := if s.left < s.right then s.left + 1 else s.left})
  let mut results := Array.replicate p.code.size none
  -- Each earlier access fits when its index takes the first trial value.
  -- On the first use of an independent input we may also test the second.
  let mut first := Array.replicate fixed.size none
  for pc in order do
    let read := sampleAt? p.graph free results pc
    if let .step (.bin fn d a b) .. := p.code[pc]! then
      if let some s := Sample.binary? read fn d a b then
        results := results.set! pc (some s)
      continue
    let some a := Access.atInstr p.code[pc]! | continue
    let some extent := sizes[a.owner]?.join | continue
    let index ← match a.index with
      | .lit n => pure n
      | .reg i =>
        let some s := read i | sizes := sizes.setIfInBounds a.owner none; continue
        if first[s.input]!.isNone then first := first.set! s.input (some (pc, a.owner, extent))
        pure s.left
    sizes := sizes.set! a.owner (some (max extent (index.toNat + a.width)))
  return ⟨sampleAt? p.graph free results, first⟩

private structure Search where
  scope : Scope
  hints : Hints
  incoming : Array (List (Nat × Edge))
  headers : Std.HashSet Nat
  trials : Thunk Trials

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
  let trials := Thunk.mk fun _ =>
    if scope.entry.isEmpty && hints.isEmpty then samples p queue else {}
  return ⟨scope,hints,incoming,headers,trials⟩

private def Sample.low (s : Sample) (k : Int) :=
  let v := if s.right ≤ s.left then s.nearby else s.right
  min (k*s.left.toNat) (k*v.toNat)

/-- With no terms to cancel or hinted factors, a constant travels
    unchanged to entry. Subtracting descriptor lower bounds cannot
    cancel a negative extent coefficient. -/
@[inline] def Scope.excludes (scope : Scope) (hints : Hints) (g : Form) :=
  scope.entry.isEmpty && (if g.terms.isEmpty then hints.isEmpty && g.offset < 0
    else g.terms.any Terms.negativeSize)

/-- Impossible residuals and trial values can only decline a search. Every proposed omission
    still needs independently checked predecessor rows. -/
private def Search.refuted (c : Search) (pc : Nat) (g : Form) : Bool := Id.run do
  if c.scope.excludes c.hints g then return true
  let (.word i,k) :: rest := g.terms | return false
  let trials := c.trials.get
  let some x := trials.word? pc i | return false
  match rest with
  | [] => return g.offset + x.low k < 0
  | [(.word j,m)] =>
    let some y := trials.word? pc j | return false
    return x.input != y.input && g.offset + x.low k + y.low m < 0
  | [(.size j,1)] =>
    let some (site,owner,size) := trials.first[x.input]?.join | return false
    return pc == site && j == owner && g.offset + x.low k + size < 0
  | _ => return false

/-- Failed searches share an antichain by program counter and linear
    part. If we could not establish an inequality, trying a stronger
    offset on the same path cannot justify the weaker one. Keep only
    the weakest missed offset. Positive evidence always takes priority. -/
private abbrev Misses := Std.TreeMap (Nat × Terms) Int

/-- Retain the strongest established offset for a shared linear part.
    A later, weaker demand can reuse it without walking the path again. -/
private def Row.offer (row : Row) (g : Form) :=
  g :: row.filter fun f => f.terms != g.terms

/-- Keep the tightest direct evidence shared by incoming edges.
    A later access to the same field can then skip the walk to the
    first sufficient read. The closure check validates any surplus. -/
private def carry (rows : Rows) (pc : Nat) (incoming : List (Nat × Edge)) (goal : Form) : Rows := Id.run do
  let tightest := fun (off : Int) (f : Form) =>
    if f.offset < off && f.terms == goal.terms then f.offset else off
  let mut common := none
  for (src,e) in incoming do
    let some w := e.writes | return rows
    unless goal.untouched w do return rows
    let prior := (rows.getD src []).foldl tightest goal.offset
    let bound := e.rules.foldl (fun off r =>
      if r.after.terms.isEmpty && r.after.offset == 0 && r.needs.obvious then
        tightest off r.before
      else off) prior
    if bound == goal.offset then return rows
    common := some (max (common.getD bound) bound)
  let some offset := common | return rows
  let g := {goal with offset}
  let local_ := rows.getD pc []
  return if local_.entails g then rows else rows.insert pc (local_.offer g)

/-- After leaving a marked PC backwards, every possible predecessor
    is strictly earlier. Include edges outside the shortest path. -/
private def Search.prefixes (c : Search) : Array Bool := Id.run do
  let mut cuts := #[]
  let mut last := 0
  for incoming in c.incoming do
    for (src,_) in incoming do last := max last src
    cuts := cuts.push (decide (last < cuts.size))
  return cuts

private inductive Demand where
  | word | extent | bound
  deriving Ord

private structure Attempt where
  seen : Misses := {}
  cuts : Array Bool := #[]
  saved : Std.TreeMap (Nat × Demand) Form := {}
  /-- All rows and transient misses added by this attempt are at or above this PC. -/
  first : Nat := 0

/-- Only cache an exact demand when its predecessors have no provisional
    facts, active headers or transient misses from this attempt. Retain
    one index, extent and index/extent relation per cut. -/
private def Attempt.key? (m : Attempt) (pc : Nat) (g : Form) : Option (Nat × Demand) := do
  guard (pc ≤ m.first && m.cuts[pc]?.getD false)
  match g.terms with
  | [(.word _,_)] => some (pc,.word)
  | [(.size _,_)] => some (pc,.extent)
  | [(.word _,_),(.size _,_)] => some (pc,.bound)
  | _ => none

private partial def derive (c : Search) (active : List (Nat × List Variable)) (rows : Rows)
    (pc : Nat) (goal : Form) : StateM Attempt (Option Rows) := do
  let known := rows.getD pc []
  if known.entails goal then return some rows
  if pc == c.scope.start && !c.scope.entry.entails goal then return none
  if c.refuted pc goal then return none
  let key := (pc,goal.terms)
  if ((← get).seen[key]?).any (goal.offset ≤ ·) then return none
  let mut active := active
  if c.headers.contains pc then
    let header := (pc,goal.terms.map Prod.fst)
    if active.contains header then return none
    active := header :: active
  let save? := (← get).key? pc goal
  if pc < (← get).first then modify fun m => {m with first := pc}
  if let some k := save? then
    if (← get).saved[k]? == some goal then
      modify fun m => {m with seen := m.seen.insert key goal.offset}
      return none
  let mut found := rows.insert pc (known.offer goal)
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
      modify fun m => {m with
        seen := m.seen.insert key goal.offset
        saved := match save? with | some k => m.saved.insert k goal | none => m.saved}
      return none
    found := next
  if pc != c.scope.start && !goal.terms.isEmpty then found := carry found pc c.incoming[pc]! goal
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
  -- Share failed roots and bounded misses at closed prefixes. Other
  -- intermediate forms can pair every current index with every earlier one.
  let cuts := if c.headers.isEmpty || pcs.size == 1 then #[] else c.prefixes
  let mut saved := {}
  let mut roots : Misses := {}
  for pc in pcs do
    if let some g := p.code[pc]?.bind goal then
      let first := if cuts.isEmpty then 0 else pc
      let (out,m) := (derive c [] rows pc g).run ⟨roots,cuts,saved,first⟩
      saved := m.saved
      -- A failure adds only this root. A success may change earlier
      -- rows and forget earlier root misses. Keep only unchanged prefixes.
      if let some ((last,_),_) := saved.maxEntry? then
        let changed := if out.isNone then pc else
          min m.first ((roots.minEntry?.map (·.1.1)).getD m.first)
        if changed < last then saved := {}
      match out with
      | some more =>
        rows := more
        -- Only a cycle can use a provisional fact from its own path.
        -- On forward edges an earlier failure is independent of that path.
        if !c.headers.isEmpty then roots := {}
      | none => roots := roots.insert (pc,g.terms) g.offset
  verify p inputs scope hints rows

/-- Only an inspected worker retains the rows behind its approved PCs. -/
structure Sites (p : CheckedProc) (frames : Frames) (scope : Scope := {}) where
  pcs : Std.HashSet Nat := {}
  observed : Rows := {}
  checked : ∀ pc a, pcs.contains pc = true → p.code[pc]?.bind Access.atInstr = some a →
    ∃ c : Certificate p frames scope, c.admits pc a := by simp

def selectSites (p : CheckedProc) (frames : Frames) (scope : Scope) (hints : Hints)
    (claims : Array Nat) (observe := false) : Sites p frames scope :=
  match establish p frames scope hints claims with
  | none => {}
  | some c =>
    let pcs := claims.toList.filter fun pc => (p.code[pc]?.bind Access.atInstr).any (c.admits pc)
    ⟨.ofList pcs,if observe then c.rows else {},fun pc a hit atPC => by
      have member : pc ∈ pcs := by simpa using hit
      exact ⟨c,by simpa [atPC] using (List.mem_filter.mp member).2⟩⟩


/-- Facts established on every external edge to a loop can differ from
    the values at its backedges. The supporting table still closes on
    the entire graph, so earlier exits and later re-entry are covered. -/
def external (p : CheckedProc) (head : Nat) (inside : Std.HashSet Nat) (facts : Row) (rows : Rows) :=
  let len := p.decl.slots.length
  (head != 0 || facts.all Form.obvious) &&
    (List.range p.code.size).all fun pc => inside.contains pc ||
      (edges len .opaque p.code[pc]!).all fun (dst,e) => dst != head ||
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
