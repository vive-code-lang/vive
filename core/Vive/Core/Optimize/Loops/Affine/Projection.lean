-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.DeferredIndex
import Vive.Core.Optimize.Loops.Affine.Solver
import Vive.Core.Optimize.Loops.Affine.Tiling
import Vive.Core.Optimize.Loops.Backing
import Vive.Core.Optimize.Loops.AccessSummary
import Vive.Core.Optimize.Loops.Summary
import Vive.Core.SlotTable
import Vive.Core.StoredWord.Scalar

namespace Vive.Core.Loops.Affine

/-- Keep the ordinary successor path shared across all non-comparison operations. -/
private def comparison? : Op → Option (Cmp × Arg × Arg)
  | .cmp cmp a b => some (cmp,a,b)
  | _ => none

/-- Follow the ordinary path by CFG edges, including relocated blocks. Side
    exits are preserved by an ordered strip and must be discharged before
    reordering. A branch with two different continuing paths needs a piecewise
    domain and is left to ordinary lowering. -/
private def walk (p : CheckedProc) (loop : Loops.Region) (start stop : Nat)
    (known : List (Nat × UInt64) := []) (stable : Nat → Bool := fun _ => false)
    (anchor : Nat := loop.header) :
    Option (Array Nat) := do
  let mut pc := start
  let mut sites := #[]
  -- With fixed inputs, revisiting a site means repeating the same path.
  -- At most one visit per member can lead to a successful projection.
  let mut remaining := loop.size
  while pc != stop do
    guard (remaining != 0 && loop.contains pc)
    remaining := remaining - 1
    match p.code[pc]! with
    | .jump dst => pc := dst
    | .step op yes no =>
      if let some (cmp,a,b) := comparison? op then
        if let some answer := cmp.eval <$> valueAt? pc a <*> valueAt? pc b then
          pc := if answer then yes else no
          continue
      -- Keep unresolved side tests. Point projection and replay must
      -- both show that no coordinate can take their failure edge.
      guard (!op.canTakeFailure || yes == no || !loop.contains no)
      sites := sites.push pc
      pc := yes
    | _ => return ← none
  return sites
where
  valueAt? (pc : Nat) : Arg → Option UInt64
    | .lit n => some n
    | .reg i => (if stable i then known.lookup i else none).orElse fun _ => match p.graph.valueAt? pc i with
      | some (.literal n) => some n
      | some v =>
        known.findSome? fun (home,n) =>
          if p.graph.valueAt? anchor home == some v then some n else none
      | _ => none

private def counterTrip (region : Loops.Region) (f : Facts p) : Option Trip := do
  let t ← f.trip
  guard (t.step == 1 && t.relation == .less && t.limit != .reg t.counter)
  guard (if t.postTest then t.phase == 1 && t.body == region.header
         else t.phase == 0 && t.test == region.header)
  return t

private def bodyStart (r : Loops.Region) (t : Trip) := if t.postTest then r.header else t.body
private def bodyStop (r : Loops.Region) (t : Trip) := if t.postTest then t.test else r.header

private def tighten (old : Option Nat) (n : Nat) := some ((old.map (min n)).getD n)

/-- A candidate may specialize an unknown dimension to fit an observed row
    pitch. Both the dependence solver and the entry guard receive that bound. -/
private def pitchCaps (caps : Caps) (accesses : Array Access) : Caps := Id.run do
  let mut result := caps
  for a in accesses do
    if a.write && a.address.column != 0 && a.address.row > a.address.column then
      result := {result with columns := tighten result.columns (a.address.row / a.address.column)}
    if a.write && a.address.row != 0 && a.address.column > a.address.row then
      result := {result with rows := tighten result.rows (a.address.column / a.address.row)}
  return result

private structure Word where
  address : Option Index := none
  maximum : Nat := StoredWord.wordMax
  deriving Inhabited

private def Word.literal (n : Nat) : Word := ⟨some {offset := n},n⟩
private def Word.constant (v : Word) : Option Nat := do
  (← v.address).constant?

private def word (values : Array Word) : Arg → Word
  | .lit n => Word.literal n.toNat
  | .reg i => values[i]!

private def Word.binary (op : Bin) (a b : Word) : Word :=
  match a.constant.map Nat.toUInt64, b.constant.map Nat.toUInt64 with
  | some x, some y => Word.literal (op.eval x y).toNat
  | x,y =>
    let address := do (← a.address).binary? op (← b.address)
    ⟨address,StoredWord.binaryUpper op x y a.maximum b.maximum⟩

/-- Point selection and replay use the same checked declaration.
    Each projection starts over from the region’s SSA bindings. -/
structure Projector (p : CheckedProc) where
  effects : EffectPlan
  slots : Thunk (SlotTable p)

@[inline] private def Projector.scalar (frame : Projector p) (i : Nat) :=
  frame.slots.get.val[i]!.ty.isScalar

/-- Inputs are the scalars read before their first definition. Every
    instruction observes its inputs before replacing any destination. -/
private structure ScalarUse where
  inputs : List Nat := []
  writes : List Nat := []

private def ScalarUse.read (u : ScalarUse) : Arg → ScalarUse
  | .reg i => {u with inputs := i :: u.inputs}
  | .lit _ => u

private def Projector.sources (frame : Projector p) (op : Op) : ScalarUse :=
  if let .call name _ args windows := op then
    let formals := p.graph.calls.get! name
    let inputs := args.zipIdx.filterMap fun (i,j) =>
      if formals[j]!.input && frame.scalar i then some i else none
    let writes := (frame.effects.writtenActuals name args).filter frame.scalar
    windows.foldr (fun w u => (u.read w.count).read w.start) {inputs,writes}
  else op.foldOperands {} (fun u role i =>
    if !frame.scalar i then u else match role with
    | .read => {u with inputs := i :: u.inputs}
    | .write | .clear => {u with writes := i :: u.writes}
    | .take | .update | .actual => ⟨i :: u.inputs,i :: u.writes⟩
    | .address => u) ScalarUse.read

@[inline] private def Projector.foldUses (frame : Projector p) (sites : Array Nat)
    (init : α) (visit : α → ScalarUse → α) : α :=
  sites.foldl (init := init) fun state pc =>
    if let .step op .. := p.code[pc]! then visit state (frame.sources op) else state

private def Projector.used (frame : Projector p) (sites : Array Nat) : ScalarUse :=
  let all := frame.foldUses sites ({} : ScalarUse) fun prior next =>
    ⟨(next.inputs.filter fun i => !prior.writes.contains i) ++ prior.inputs, next.writes ++ prior.writes⟩
  ⟨all.inputs.eraseDups,all.writes.eraseDups⟩

/-- Invariance needs only the definitions in a loop. Multiple modes
    and adjacent siblings share this set. -/
private def Projector.written (frame : Projector p) (sites : Array Nat) : List Nat :=
  (frame.foldUses sites [] fun writes u => u.writes ++ writes).eraseDups

private def independent (setup body : ScalarUse) (row column : Nat) :=
  let outside := fun i => i != row && i != column
  !setup.inputs.contains column && !setup.writes.contains row && !body.writes.contains row &&
    setup.inputs.all (fun i => !outside i || (!setup.writes.contains i && !body.writes.contains i)) &&
    body.inputs.all (fun i => !outside i || !body.writes.contains i)

private def disjointSlots (frame : Projector p) (a b : Stage) :=
  let left := frame.used a.body
  let right := frame.used b.body
  let apart := fun (x y : ScalarUse) => x.writes.all fun i =>
    (i == a.column && i == b.column) || !y.inputs.contains i
  apart left right && apart right left

private def scalarPrefix (p : CheckedProc) (pcs : Array Nat) := pcs.all fun pc =>
  match p.code[pc]! with
  | .step (.set ..) .. | .step (.bin ..) .. | .step (.select ..) .. => true
  | _ => false

private def incrementOnly (p : CheckedProc) (pcs : Array Nat) (counter : Nat) :=
  pcs.all fun pc => match p.code[pc]! with
    | .step (.bin .add d (.reg i) (.lit 1)) .. | .step (.bin .add d (.lit 1) (.reg i)) .. =>
      d == counter && i == counter
    | _ => false

private def resetCounter (frame : Projector p) (pcs : Array Nat) (counter : Nat) :=
  pcs.toList.reverse.findSome? fun pc => match p.code[pc]! with
    | .step (.set d (.lit n)) .. => if d == counter then some (n == 0) else none
    | .step op .. => if (frame.sources op).writes.contains counter then some false else none
    | _ => none

private structure Projection where
  words : Array Word
  accesses : Array Relation := #[]

private def Projection.read (q : Projection) (arg : Arg) := word q.words arg
private def Projection.assign (q : Projection) (i : Nat) (v : Word) :=
  {q with words := q.words.set! i v}

/-- Scalar intervals resolve checks such as a zero high product. An
    addend is also bounded by the sum if neither operand changed and
    the largest possible sum fits in a word. -/
private def Projection.checkHolds (q : Projection) (p : CheckedProc) (pc : Nat)
    (cmp : Cmp) (x y : Arg) : Bool := Id.run do
  let upper := fun a => StoredWord.ceiling (q.read a).maximum
  if cmp.onIntervals (StoredWord.minimum x) (upper x) (StoredWord.minimum y) (upper y) == some true then
    return true
  unless cmp == .le do return false
  let .reg i := y | return false
  let some (.result sum _ true) := p.graph.valueAt? pc i | return false
  let .step (.bin .add d a b) next _ := p.code[sum]! | return false
  -- The other addend need not be a live SSA operand of the comparison.
  -- Require consecutive sites of one block and a separate result home.
  return next == pc && p.graph.heads[pc]! != pc && i == d &&
    (x == a || x == b) && a != y && b != y &&
    (q.read a).maximum + (q.read b).maximum < UInt64.size

/-- Capture the index before writing a destination that may hold it.
    Width is in the storage descriptor's units. -/
private def Projection.access (q : Projection) (view : Nat) (index : Arg)
    (width : Nat) (write : Bool) : Option Projection := do
  let address ← (q.read index).address
  return {q with accesses := q.accesses.push ⟨view,address,width,write⟩}

private def Projection.call (q : Projection) (frame : Projector p)
    (name : String) (args : List Nat) (windows : List CallWindow) : Option Projection := do
  let actuals := args.toArray
  let mut inputs := actuals.map fun i =>
    {constant := q.words[i]!.constant.map Nat.toUInt64, maximum := q.words[i]!.maximum : AccessSummary.Input}
  for w in windows do
    let start ← (q.read w.start).constant
    let count ← (q.read w.count).constant
    inputs := inputs.modify w.position fun a => {a with window := some (start,count)}
  if let some s := AccessSummary.project? frame.effects name inputs then
    let address := fun (i : AccessSummary.Index) => match i.input with
      | none => some {offset := i.offset}
      | some j => (q.words[actuals[j]!]!.address).bind (·.add? {offset := i.offset})
    let mut out := q
    for a in s.accesses do
      out := {out with accesses := out.accesses.push ⟨actuals[a.view]!,← address a.index,a.width,a.write⟩}
    for (i,j) in args.zipIdx do
      if frame.scalar i then
        let word := s.outputs[j]!
        out := out.assign i ⟨word.index.bind address,word.maximum⟩
    return out
  let summary := frame.effects.summary name args.length
  guard (windows.isEmpty && summary.pure && summary.total && args.all frame.scalar)
  return (frame.effects.writtenActuals name args).foldl (fun out i => out.assign i {}) q

private def projectStep (frame : Projector p) (q : Projection) (pc : Nat) :
    Option Projection := do
  let .step op .. := p.code[pc]! | none
  match op with
  | .set d a => return q.assign d (q.read a)
  | .bin op d a b => return q.assign d ((q.read a).binary op (q.read b))
  | .cmp cmp x y =>
    guard (q.checkHolds p pc cmp x y)
    return q
  | .select cmp d a b l r =>
    if let some x := (q.read a).constant then
      if let some y := (q.read b).constant then
        return q.assign d (q.read (if cmp.eval x.toUInt64 y.toUInt64 then l else r))
    let minimum := StoredWord.selectsMin cmp a b l r
    let l := q.read l; let r := q.read r
    return q.assign d ⟨if l.address == r.address then l.address else none,
      if minimum then min l.maximum r.maximum else max l.maximum r.maximum⟩
  | .clear i | .drop i =>
    guard (frame.scalar i)
    return q.assign i {}
  | .countZeros _ d _ => return q.assign d ⟨none,64⟩
  | .lookup i table =>
    let src := q.words[i]!
    let v : AccessSummary.Word := ⟨src.constant.map fun k => ⟨none,k⟩,src.maximum⟩
    let result ← v.lookup? table
    return q.assign i ⟨result.constant?.map (fun n => {offset := n.toNat}),result.maximum⟩
  | .load d view i => return (← q.access view i 1 false).assign d {}
  | .byteLoad d view i layout =>
    return (← q.access view i layout.bytes false).assign d ⟨none,layout.maxValue.toNat⟩
  | .store view i _ => q.access view i 1 true
  | .byteStore view i value layout =>
    guard ((q.read value).maximum ≤ layout.maxValue.toNat)
    q.access view i layout.bytes true
  | .call name _ args windows => q.call frame name args windows
  | _ => none

private def axisWord (dim : Dimension) (i : Nat) : Word :=
  ⟨some (Index.coordinate i),dim.maximum.elim StoredWord.wordMax (·-1)⟩

private def initial (frame : Projector p) (region : Loops.Region) (known : List (Nat × UInt64)) : Projection :=
  let empty := Array.replicate frame.slots.get.val.size ({} : Word)
  let initial := (p.graph.bindingsAt region.header).foldl (init := empty) fun ws i v =>
    match v with
    | .literal n => ws.set! i (Word.literal n.toNat)
    | .boolean _ | .vacant => ws
    | _ => if invariant region v then ws.set! i {address := some {base := some i}} else ws
  ⟨known.foldl (fun ws (i,n) => ws.set! i (Word.literal n.toNat)) initial,#[]⟩

private def applySite (frame : Projector p) (q : Projection) (pc : Nat) : Except String Projection := do
  let some q := projectStep frame q pc |
    throw s!"point operation ^{pc} lacks an affine address, a fitted value or a total effect summary"
  (accessBudget q.accesses.size).mapError (Refusal.message "")
  return q

private partial def projectActions (frame : Projector p) (dims : Array Dimension)
    (start : Projection) (actions : List Action) : Except String Projection := do
  let mut q := start
  for action in actions do
    match action with
    | .site pc => q ← applySite frame q pc
    | .repeatAxis axis nested =>
      let dim := dims[axis]!
      let bound := q.read dim.limit
      let ⟨reads,writes⟩ := frame.used (Action.sites nested)
      -- The arbitrary inner iteration must see every possible carried value.
      -- Its executable body still performs all updates in the original order.
      for home in reads do
        if writes.contains home then q := q.assign home {}
      q := q.assign dim.home (axisWord dim axis)
      q ← projectActions frame dims q nested
      for home in writes do
        let v := q.words[home]!
        let address := v.address.filter fun i => i.terms.all (·.axis < axis)
        q := q.assign home {v with address}
      q := q.assign dim.home bound
  return q

/-- Identify the checked value copied by a point, independent of spelling
    of the address calculation or copies of the loaded value. -/
private def copiesElement (p : CheckedProc) (body : Array Nat) : Bool := body.any fun pc => Id.run do
  let .step (.byteStore _ _ (.reg value) dstLayout) .. := p.code[pc]! | return false
  let some (.result read _ true) := p.graph.valueAt? pc value | return false
  let .step (.byteLoad _ _ _ srcLayout) .. := p.code[read]! | return false
  return srcLayout == dstLayout && body.contains read

private def project (frame : Projector p) (region : Loops.Region)
    (row : Option Nat) (column : Nat) (before body : Array Nat) (dimensions : Array Dimension)
    (known : List (Nat × UInt64) := []) (program : List Action := []) : Except String Stage := do
  let mut q := initial frame region known
  if let some i := row then q := q.assign i (axisWord dimensions[0]! 0)
  for pc in before do q ← applySite frame q pc
  let c := if row.isSome then 1 else 0
  q := q.assign column (axisWord dimensions[c]! c)
  if program.isEmpty then
    for pc in body do q ← applySite frame q pc
  else q ← projectActions frame dimensions q program
  if q.accesses.isEmpty then throw "point has no memory accesses"
  let projected : Option (Array Access) := q.accesses.mapM fun r => r.project? dimensions row.isSome
  let accesses ← projected.elim
    (throw "an ordered inner axis has no bounded access window") pure
  let copies := row.isSome && dimensions.size == 2 && accesses.size == 2 && copiesElement p body
  return {origin := region.header,row,column,beforeColumn := before,body,accesses,
          relations := q.accesses,actions := program,dimensions,copiesElement := copies}

/-- Replay the scheduled point, including ordered inner axes and call
    windows. Its entry guard must cover exactly the projected accesses
    of this code, including their widths and any invariant base. -/
def Plan.validates (a : Plan p) (info : Info p) (frame : Projector p) : Bool := Id.run do
  let changed := frame.effects.region frame.slots.get a.members
  for s in a.stages do
    let some r := info.atHeader? s.origin | return false
    if !s.actions.isEmpty && Action.sites s.actions != s.body then return false
    unless (s.beforeColumn ++ s.body).all r.contains do return false
    let .ok step := project frame r s.row s.column s.beforeColumn s.body s.dimensions a.constants s.actions
      | return false
    unless step.accesses == s.accesses && step.copiesElement == s.copiesElement &&
        s.accesses.all (fun field => changed.stableExtent field.view) do return false
  return true

/-- A repeated request for the same views yields exactly the same backing
    information. The witness ties the whole procedure and effect plan to
    the cached table, including the order of its descriptor indices. -/
private abbrev Origins (frame : Projector p) (views : List Nat) :=
  {table : Thunk (Backings p) // table.get = frame.effects.backings frame.slots.get views.toArray}

/-- Consecutive candidates often use the same streams. Carry the last
    request across candidates without retaining every worker-sized table. -/
private abbrev Search (frame : Projector p) :=
  StateM (Option (Sigma (Origins frame)))

@[inline] private def search (frame : Projector p) (run : Search frame α) : α :=
  run.run' none

private def originsFor (frame : Projector p) (views : List Nat) : Search frame (Origins frame views) := do
  if let some saved ← get then
    if h : saved.1 = views then return h ▸ saved.2
  let origins : Origins frame views := ⟨deferredIndex fun _ => frame.effects.backings frame.slots.get views.toArray, rfl⟩
  set (some (⟨views,origins⟩ : Sigma (Origins frame)))
  return origins

private def guarded (frame : Projector p) (r : Region) (observed : Footprint) :
    Search frame (Option Region) := do
  let accesses := r.stages.toList.flatMap (·.accesses.toList)
  let views := (accesses.map (·.view)).eraseDups
  unless views.all observed.stableExtent do return none
  let origins ← originsFor frame views
  let writers := (accesses.filterMap fun a => if a.write then some a.view else none).eraseDups
  let mut disjoint := []
  for a in writers do
    for b in views do
      if a != b && !(writers.contains b && b < a) then
        match origins.val.get.separationAt r.entry false a b with
        | .proved => pure ()
        | .guard x y => disjoint := (min x y,max x y) :: disjoint
        | .unknown => return none
  return some {r with disjoint}

private structure Loop where
  region : Loops.Region
  trip : Trip
  effects : Thunk RegionEffects
  writes : Thunk (List Nat)
  ordinary : Thunk (Option Stage)

private def limitCap (known : List (Nat × UInt64)) : Arg → Option Nat
  | .lit n => some n.toNat
  | .reg i => (known.lookup i).map UInt64.toNat

private def dimension (t : Trip) (known : List (Nat × UInt64)) : Dimension :=
  ⟨t.counter,t.limit,limitCap known t.limit,none⟩

/-- The unconditional point of a leaf supplies both the strip and either
    side of a sibling pair. A specialized path needs its own projection. -/
private def leafStage? (frame : Projector p) (r : Loops.Region) (t : Trip)
    (known : List (Nat × UInt64) := []) (stable : Nat → Bool := fun _ => false) : Option Stage := do
  let sites ← walk p r (bodyStart r t) (bodyStop r t) known stable
  (project frame r none t.counter #[] sites #[dimension t known] known).toOption

/-- Descend through source loops without permuting their inner coordinates.
    Counted inner loops can carry a private reduction. Their bound must fit
    a static or guarded interval so its footprint can be projected. -/
private partial def pointProgram (frame : Projector p)
    (loops : Std.HashMap Nat Loop) (l : Loop) (known : List (Nat × UInt64))
    (stable : Nat → Bool) (anchor : Nat) (dimensions : Array Dimension) :
    Except String (List Action × Array Dimension) := do
  let path := fun start stop => (walk p l.region start stop known stable anchor).elim
    (throw "point body has unresolved control flow") pure
  if l.region.children.isEmpty then
    return ((← path (bodyStart l.region l.trip) (bodyStop l.region l.trip)).toList.map Action.site,dimensions)
  let #[h] := l.region.children | throw "point contains multiple unsequenced loops"
  let some child := loops[h]? | throw "inner iteration domain is unknown"
  let before ← path (bodyStart l.region l.trip) h
  let after ← path child.trip.exit (bodyStop l.region l.trip)
  unless resetCounter frame before child.trip.counter == some true do throw "inner counter has an unknown start"
  if dimensions.any (·.home == child.trip.counter) then throw "nested axes share a counter"
  if let .reg home := child.trip.limit then
    unless stable home do throw "inner reduction has a changing bound"
  let inner := dimension child.trip known
  let some maximum := inner.maximum | throw "inner reduction has no bounded footprint"
  unless maximum > 0 do throw "inner reduction may have no first iteration"
  let axis := dimensions.size
  let dims := dimensions.push inner
  let (body,dims) ← pointProgram frame loops child known stable anchor dims
  return (before.toList.map Action.site ++ [.repeatAxis axis body] ++ after.toList.map Action.site,dims)

/-- Derive a bounding rectangle for a nondecreasing affine inner limit. Its
    domain predicate still controls which original iterations execute. -/
private def columnBox (bound : Index) (row : Dimension) : Option (Arg × Option Nat) := do
  guard (bound.base.isNone && bound.terms.all fun t => t.axis == 0 && t.divisor > 0)
  if let some n := row.maximum then
    let upper := bound.eval (fun _ => n-1) (fun _ => 0)
    guard (0 < upper && upper < UInt64.size)
    return (.lit upper.toUInt64,some upper)
  let [t] := bound.terms | none
  guard (t.scale == 1 && bound.offset ≤ 1)
  return (row.limit,none)

private def strip? (p : CheckedProc) (l : Loop) : Option (Plan p) := do
  let maximum := limitCap [] l.trip.limit
  guard (maximum != some 1)
  let stage ← l.ordinary.get
  let r : Region := ⟨l.region.header,l.trip.exit,l.region.members,.lit 1,l.trip.limit,
    ⟨some 1,maximum⟩,#[stage],[],[]⟩
  guard (stage.accesses.size ≥ 2 || stage.accesses.any (·.write))
  guard (stage.accesses.all fun a => l.effects.get.stableExtent a.view)
  (Plan.certify p r .strip (r.tileWidth .strip)).toOption

private def projectNest (frame : Projector p) (loops : Std.HashMap Nat Loop) (outer inner : Loop)
    (known : List (Nat × UInt64)) : Except String Region := do
  unless outer.region.children == #[inner.region.header] && outer.trip.counter != inner.trip.counter do
    throw "the nest has multiple children or shares a counter"
  let stable := fun i => !outer.writes.get.contains i
  let before ← (walk p outer.region (bodyStart outer.region outer.trip) inner.region.header known stable).elim
    (throw "row entry has unresolved control flow") pure
  let after ← (walk p outer.region inner.trip.exit (bodyStop outer.region outer.trip)).elim
    (throw "row continuation has unresolved control flow") pure
  unless scalarPrefix p before && resetCounter frame before inner.trip.counter == some true do
    throw "row setup has effects or does not initialize the column"
  unless incrementOnly p after outer.trip.counter do throw "row completion observes a carried result"
  let rowDim := dimension outer.trip known
  let mut colDim := dimension inner.trip known
  let mut columns := inner.trip.limit
  if let .reg home := inner.trip.limit then
    if !stable home then
      let mut setup := (initial frame outer.region known).assign outer.trip.counter (axisWord rowDim 0)
      for pc in before do
        setup ← (projectStep frame setup pc).elim (throw "column limit has an opaque definition") pure
      let some expr := setup.words[home]!.address | throw "column count is data dependent"
      let some (box,maximum) := columnBox expr rowDim | throw "column domain lacks a nonwrapping bounding box"
      columns := box
      colDim := {colDim with maximum, dependent := some expr}
  let (program,dims) ← pointProgram frame loops inner known stable outer.region.header #[rowDim,colDim]
  let sites := Action.sites program
  let body := frame.used sites
  if let .reg home := inner.trip.limit then
    if body.writes.contains home then throw "point body replaces its column bound"
  unless independent (frame.used before) body outer.trip.counter inner.trip.counter do
    throw "point body or row setup carries a scalar across iterations"
  let caps : Caps := ⟨rowDim.maximum,colDim.maximum⟩
  let stage ← project frame outer.region (some outer.trip.counter) inner.trip.counter before sites dims known
    (if dims.size > 2 then program else [])
  return ⟨outer.region.header,outer.trip.exit,outer.region.members,outer.trip.limit,columns,
    pitchCaps caps stage.accesses,#[stage],[],known⟩

private def nestRegion (frame : Projector p) (loops : Std.HashMap Nat Loop) (outer inner : Loop)
    (known : List (Nat × UInt64)) : Search frame (Except String Region) := do
  let candidate := projectNest frame loops outer inner known
  let .ok r := candidate | return candidate
  let some fitted ← guarded frame r outer.effects.get.continuing
    | return .error "storage provenance or a stable extent is missing"
  return .ok fitted

private def order? (r : Region) : Option Kind := do
  let accesses := r.stages[0]!.accesses
  let rowLocal := accesses.any fun a => a.address.row != 0 && a.address.row < a.address.column
  let columnLocal := accesses.any fun a => a.address.column != 0 && a.address.column < a.address.row
  if rowLocal then return if columnLocal then .tile else .interchange
  -- Hoist the complete extent test around an ordered reduction nest.
  -- The source-contiguous coordinate and all reduction updates keep their order.
  guard (r.dimensions.size > 2 && accesses.size ≥ 2 && (r.dimensions[2]!.maximum).any (· ≥ 4))
  return .strip

/-- Version an invariant mode switch only when it divides the loop body.
    The original edge still decides the mode on a miss. Keep the ordinary
    input context first, and spend at most two extra projections per nest. -/
private def contexts (p : CheckedProc) (l : Loop) (known : List (Nat × UInt64)) :=
  Id.run do
    let region := l.region
    let homes := deferredIndex fun _ => p.graph.bindingsAt region.header
    let live := fun i => p.occupiedAt region.header i
    let stable := fun i => live i && !l.writes.get.contains i
    let known := known.filter fun (i,_) => live i && (stable i || (homes.get[i]?).any (invariant region))
    for pc in region.members do
      let .step (.cmp .eq a b) yes no := p.graph.sites[pc]!.instruction | continue
      unless yes != no && region.contains yes && region.contains no do continue
      let pair : Option (SSA.Value × UInt64) := match a,b with
        | .use v,.literal k | .literal k,.use v => some (v,k)
        | .use v,.use (.literal k) | .use (.literal k),.use v => some (v,k)
        | _,_ => none
      let some (v,k) := pair | continue
      let actual := p.graph.sites[pc]!.homes.lookup v
      let source := (actual.filter stable).orElse fun _ =>
        if invariant region v then (homes.get.toList.find? (fun (i,atHeader) => live i && atHeader == v)).map Prod.fst
        else none
      let some i := source | continue
      if (known.lookup i).isSome then continue
      return [known,(i,k) :: known,(i,if k == 0 then 1 else 0) :: known]
    return [known]

private def nested? (frame : Projector p) (loops : Std.HashMap Nat Loop) (outer inner : Loop)
    (known : List (Nat × UInt64)) : Search frame (Option (Plan p)) := do
  for ctx in contexts p outer known do
    let .ok r ← nestRegion frame loops outer inner ctx | continue
    let some kind := order? r | return none
    if let .ok plan := Plan.certify p r kind (r.tileWidth kind) then return some plan
  return none

/-- Follow the unique bridge and require it to initialize the second
    counter. An intervening effect or a different domain keeps both loops. -/
private def nextSibling? (frame : Projector p) (loops : Std.HashMap Nat Loop)
    (a : Loop) : Option (Loop × Array Nat) := do
  let mut pc := a.trip.exit
  let mut bridge := #[]
  while !bridge.contains pc do
    if let some b := loops[pc]? then
      guard (a.region.header != b.region.header && a.region.parent == b.region.parent && a.trip.limit == b.trip.limit)
      guard (resetCounter frame bridge b.trip.counter == some true)
      guard (bridge.all fun site => match p.code[site]! with
        | .step (.set d _) .. => d == b.trip.counter | _ => true)
      return (b,bridge)
    bridge := bridge.push pc
    match p.code[pc]? with
    | some (.jump dst) | some (.step (.set _ (.lit 0)) dst _) => pc := dst
    | _ => return ← none
  none

private def outerStage (frame : Projector p) (loops : Std.HashMap Nat Loop)
    (l : Loop) (known : List (Nat × UInt64)) (stable : Nat → Bool) : Option Stage :=
  if l.region.children.isEmpty then
    if known.isEmpty then l.ordinary.get else leafStage? frame l.region l.trip known stable
  else do
    let first := dimension l.trip known
    let (body,dims) ← (pointProgram frame loops l known stable l.region.header #[first]).toOption
    (project frame l.region none l.trip.counter #[] (Action.sites body) dims known body).toOption

/-- Fuse the outer iterations of adjacent stages. Each stage executes its
    complete ordered point program, including any inner reductions. Thus
    the only cross-stage reversal has a later producer outer coordinate. -/
private def sibling? (frame : Projector p) (loops : Std.HashMap Nat Loop)
    (a b : Loop) (bridge : Array Nat) (known : List (Nat × UInt64)) :
    Search frame (Option (FusionAssessment × Option (Plan p))) := do
  let members := a.region.members ++ bridge ++ b.region.members
  if !(bodyBudget members.size).isOk then return none
  let between := frame.written bridge
  let stable := fun i => !between.contains i && !a.writes.get.contains i && !b.writes.get.contains i
  if let .reg bound := a.trip.limit then
    unless stable bound do return none
  let known := known.filter (stable ·.1)
  let live := p.occupiedAt a.region.header
  let mut refusal := none
  for left in contexts p a known do
    for right in contexts p b left do
      let ctx := (left ++ right).eraseDups
      unless ctx.all (fun (i,_) => stable i && live i) do continue
      let some l := outerStage frame loops a ctx stable | continue
      let some r := outerStage frame loops b ctx stable | continue
      unless l.accesses.any (fun x => x.write && r.accesses.any (fun y => x.view == y.view)) do continue
      let region : Region := ⟨a.region.header,b.trip.exit,members,.lit 1,a.trip.limit,
        ⟨some 1,limitCap ctx a.trip.limit⟩,#[l,r],[],ctx⟩
      -- Exiting the first stage enters the bridge and the next stage.
      let changed := a.effects.get.footprint.join (frame.effects.region frame.slots.get bridge)
      let some region ← guarded frame region (changed.join b.effects.get.continuing) | continue
      match Plan.certify p region .fusion 1 with
      | .error why =>
        let reason := why.message "a later producer can overlap an earlier consumer"
        if refusal.isNone then refusal := some (⟨b.region.header,region,false,reason⟩,none)
      | .ok plan =>
        if disjointSlots frame l r then return some (⟨b.region.header,region,true,""⟩,some plan)
        if refusal.isNone then refusal := some (⟨b.region.header,region,false,"a stage reads a scalar carried by the other"⟩,none)
  return refusal

private def tripIndex (frame : Projector p) (info : Info p) (facts : Array (Facts p)) : Std.HashMap Nat Loop := Id.run do
  let mut loops := {}
  for r in info.regions, f in facts do
    if let some t := counterTrip r f then
      let writes := deferredIndex fun _ => frame.written r.members
      let ordinary := if r.children.isEmpty then deferredIndex fun _ => leafStage? frame r t
        else Thunk.pure none
      loops := loops.insert r.header ⟨r,t,f.effects,writes,ordinary⟩
  return loops

def Projector.assess (frame : Projector p) (info : Info p) (facts : Array (Facts p))
    (constantsAt : Loops.Region → List (Nat × UInt64) := fun _ => []) :
    Array Assessment := search frame do
  let mut out := #[]
  let loops := tripIndex frame info facts
  for r in info.regions do
    let mut assessment : Assessment := {header := r.header}
    if let .error why := bodyBudget r.size then
      out := out.push {assessment with reason := why.message ""}
      continue
    if let #[child] := r.children then
      if let some outer := loops[r.header]? then
        if let some inner := loops[child]? then
          for ctx in contexts p outer (constantsAt r) do
            match ← nestRegion frame loops outer inner ctx with
            | .error reason => assessment := {assessment with reason}
            | .ok model =>
              let swap := Plan.certify p model .interchange (model.tileWidth .interchange)
              let tile := Plan.certify p model .tile (model.tileWidth .tile)
              let preferred := order? model
              let reason := match swap,tile with
                | .error why,.error _ => why.message "reversed accesses can conflict"
                | _,_ => if preferred.isNone then "source order is already contiguous" else ""
              assessment := ⟨r.header,some model,swap.isOk,tile.isOk,preferred,reason,none⟩
              break
        else assessment := {assessment with reason := "inner trip is unknown"}
      else assessment := {assessment with reason := "outer trip is unknown"}
    if let some a := loops[r.header]? then
      if let some (b,bridge) := nextSibling? frame loops a then
        if let .error why := bodyBudget (r.size + bridge.size + b.region.size) then
          assessment := {assessment with reason := why.message ""}
        else if let some (fusion,_) ← sibling? frame loops a b bridge (constantsAt r) then
          assessment := {assessment with fusion := some fusion}
    if r.children.size == 1 || assessment.fusion.isSome || !assessment.reason.isEmpty then out := out.push assessment
  return out

def Projector.select (frame : Projector p) (info : Info p) (facts : Array (Facts p))
    (constantsAt : Loops.Region → List (Nat × UInt64) := fun _ => []) :
    Array (Plan p) := search frame do
  if info.regions.isEmpty then return #[]
  let loops := tripIndex frame info facts
  let mut result := #[]
  for region in info.regions do
    if !(bodyBudget region.size).isOk then continue
    let some l := loops[region.header]? | continue
    if let #[child] := region.children then
      if let some inner := loops[child]? then
        if let some plan ← nested? frame loops l inner (constantsAt region) then result := result.push plan
    if let some plan := strip? p l then result := result.push plan
    if let some (b,bridge) := nextSibling? frame loops l then
      if let some (_,some plan) ← sibling? frame loops l b bridge (constantsAt region) then
        result := result.push plan
  return result

end Vive.Core.Loops.Affine
