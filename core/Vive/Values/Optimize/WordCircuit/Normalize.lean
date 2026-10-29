import Vive.Values.Optimize.WordCircuit

/-! Rebuild equivalent expressions in one graph. Each Boolean atom is an
    entire word, with the same function applied independently to every bit.
    Short, unshared addition chains share a canonical operand order. -/
namespace Vive.Values.WordCircuit.Normalize

inductive Decision where
  | leaf (value : Bool)
  | test (atom : Lane) (no yes : Decision)
  deriving DecidableEq, Inhabited

def Decision.eval (value : Lane → Bool) : Decision → Bool
  | .leaf b => b
  | .test x no yes => if value x then yes.eval value else no.eval value

/-- Both decisions already order their variables. Only a matching root can
    consume the next variable; a remaining test at the end declines the cut. -/
def Decision.restrict (tree : Decision) (atom : Lane) (bit : Bool) : Decision :=
  match tree with
  | .test x no yes => if x = atom then (if bit then yes else no) else tree
  | .leaf _ => tree

/-- An atom with identical branches cannot affect a bit of the result. -/
def Decision.branch (atom : Lane) (no yes : Decision) : Decision :=
  if no = yes then no else .test atom no yes

/-- Put both decisions in the same variable order. If a variable is missing
    from that order, the remaining decision cannot yield a leaf. -/
def Decision.combine (op : Bool → Bool → Bool) : List Lane → Decision → Decision → Option Decision
  | [], .leaf a, .leaf b => some (.leaf (op a b))
  | [], _, _ => none
  | x :: rest, a, b => do
    let no ← combine op rest (a.restrict x false) (b.restrict x false)
    let yes ← combine op rest (a.restrict x true) (b.restrict x true)
    return .branch x no yes

private def Decision.emit : Decision → Build Lane
  | .leaf b => pure (.literal (if b then 0xffffffff else 0))
  | .test x no yes => do
    let low ← no.emit
    let high ← yes.emit
    if low == high then return low
    if low == .literal 0 then
      if high == .literal 0xffffffff then return x
      return ← Gate.band.build x high
    if high == .literal 0xffffffff then return ← Gate.bor.build x low
    let delta ← Gate.xor.build low high
    let selected ← Gate.band.build x delta
    Gate.xor.build low selected

private structure Cut where
  lane : Lane
  atoms : List Lane
  decision : Decision
  summands : List Lane := []
  deriving Inhabited

private def opaqueLane (x : Lane) : Cut :=
  if x == .literal 0 then ⟨x,[],.leaf false,[]⟩
  else if x == .literal 0xffffffff then ⟨x,[],.leaf true,[]⟩
  else ⟨x,[x],.test x (.leaf false) (.leaf true),[]⟩

private def operand (nodes : Array Cut) : Lane → Option Cut
  | .literal x => some (opaqueLane (.literal x))
  | .node i => nodes[i]?

private def bitwise : Gate → Option (Bool → Bool → Bool)
  | .band => some (· && ·)
  | .bor => some (· || ·)
  | .xor => some (· ^^ ·)
  | _ => none

def ordered (terms : List Lane) : List Lane := terms.mergeSort (fun x y => compare x y != .gt)

private def Cut.terms (cut : Cut) : List Lane :=
  if cut.summands.isEmpty then [cut.lane] else cut.summands

private def addChain (a b : Cut) (shared : Bool) : Build Cut := do
  let terms := a.terms ++ b.terms
  if terms.length > 32 then return opaqueLane (← Gate.add.build a.lane b.lane)
  let terms := ordered terms
  let mut lane := Lane.literal 0
  for term in terms do lane ← Gate.add.build lane term
  return { opaqueLane lane with summands := if shared then [] else terms }

private def normalize (nodes : Array Cut) (node : Node) (shared : Bool) : Build Cut := do
  match node with
  | .input i => return opaqueLane (← intern (.input i))
  | .gate op left right =>
    let some a := operand nodes left | failure
    let some b := operand nodes right | failure
    if op == .add then return ← addChain a b shared
    if let some truth := bitwise op then
      let atoms := (a.atoms ++ b.atoms).eraseDups
      if atoms.length ≤ 3 then
        let sorted := ordered atoms
        let some tree := Decision.combine truth sorted a.decision b.decision | failure
        let lane ← tree.emit
        if sorted.contains lane || lane matches .literal _ then return opaqueLane lane
        return ⟨lane,sorted,tree,[]⟩
    return opaqueLane (← op.build a.lane b.lane)

private def sampleLane (values : Array UInt32) : Lane → UInt32
  | .literal x => x
  | .node i => values.getD i 0

/-- Count uses while assigning each input word its index. Different outputs
    disprove equivalence. Equal samples still require exact normalization. -/
private def usesIfSampleAgrees? (graph : Graph) (actual expected : Array Word) :
    Option (Array Nat) := Id.run do
  let mut counts := Array.replicate graph.nodes.size 0
  let mut values := Array.emptyWithCapacity graph.nodes.size
  for node in graph.nodes do
    match node with
    | .input i => values := values.push i.toUInt32
    | .gate op a b =>
      values := values.push (op.eval (sampleLane values a) (sampleLane values b))
      if let .node i := a then counts := counts.modify i (·+1)
      if let .node i := b then counts := counts.modify i (·+1)
  for i in [:actual.size] do
    unless sampleLane values actual[i]!.low == sampleLane values expected[i]!.low do return none
  return some counts

/-- Rebuild both output vectors in the same graph so equal lanes denote the
    same expression. Shared sums remain single operands in their consumers. -/
def equivalent (graph : Graph) (actual expected : Array Word) : Bool := Id.run do
  unless actual.size == expected.size && actual.all Word.narrow do return false
  let some counts := usesIfSampleAgrees? graph actual expected | return false
  let normalizeBoth : Build Bool := do
    let mut nodes := Array.emptyWithCapacity graph.nodes.size
    for node in graph.nodes do
      let shared := counts[nodes.size]! > 1
      nodes := nodes.push (← normalize nodes node shared)
    for i in [:actual.size] do
      let some a := operand nodes actual[i]!.low | failure
      let some b := operand nodes expected[i]!.low | failure
      unless a.lane == b.lane do return false
    return true
  let fresh : Graph := {
    nodes := Array.emptyWithCapacity graph.nodes.size
    ids := Std.HashMap.emptyWithCapacity graph.nodes.size }
  return (normalizeBoth.run fresh).any (·.1)

end Vive.Values.WordCircuit.Normalize
