-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.CallPlan
import Vive.Core.Optimize.ContextCalls.Index
import Vive.Core.SSA.Arguments

/-! Collect the literal inputs at each call and group sites by the inputs
    they have in common. Package pricing and worker specialization share
    the same site order and argument positions. -/
namespace Vive.Core.ContextCalls

def Arguments.seed (args : Arguments) : SSA.Environment :=
  args.foldl (fun env (i,n) => env.insert (.input i) n) {}

structure Group where
  arguments : Arguments
  sites : List Site
  count : Nat

/-- Formal inputs shared by every incoming site of an earlier worker. -/
abbrev SharedInputs := Std.HashMap String (Std.HashMap Nat UInt64)

@[inline] private def Site.literal? (s : Site) (inputs : Option (Std.HashMap Nat UInt64))
    (actual : SSA.Binding) : Option UInt64 :=
  let i := actual.home
  let materialized? := fun slot => if slot < s.firstLocal then none else s.literals.get[slot]?
  match actual.input? <|> s.caller.graph.valueAt? s.pc i with
  | some (.literal k) => some k
  | some (.input j) => materialized? i <|> inputs.bind (·[j]?)
  | some (.result pc _ true) =>
    match s.caller.code[pc]! with
    | .step (.scalar _ (.integer op (.lit a) (.lit b))) .. =>
      if op.dst == .octet then none else op.eval a b
    | .step (.bin op _ (.lit a) (.lit b)) .. => some (op.eval a b)
    | _ => materialized? i
  | _ => materialized? i

-- The sparse tuple is sorted by formal position. Walk both rows once until
-- an actual needs a fact from the caller to justify its constant value.
private def Site.forwards (s : Site) (tuple : Arguments) : Bool :=
  s.args?.any (walk 0 tuple)
where
  walk : Nat → Arguments → List SSA.Binding → Bool
    | _, [], _ => false
    | base, (i,_) :: rest, args =>
      match args.drop (i - base) with
      | [] => false
      | a :: tail => (s.literal? none a).isNone || walk (i+1) rest tail

def Group.requireCallers (g : Group) (known : SharedInputs) (needed : Std.HashSet String) :=
  g.sites.foldl (init := needed) fun acc site =>
    let name := site.caller.decl.name
    if known.contains name && !acc.contains name && site.forwards g.arguments then acc.insert name else acc

-- The operands belong to the checked graph. Borrow their list when
-- collecting known inputs so we allocate just the sparse tuple.
set_option compiler.reuse false in
private def Site.formals (s : Site) (positions : List (Option Nat)) (known : SharedInputs) : Arguments := Id.run do
  let some args := s.args? | return []
  return collect (s.literal? known[s.caller.decl.name]?) positions args
where
  @[specialize] collect (literal? : SSA.Binding → Option UInt64) : List (Option Nat) → List SSA.Binding → Arguments
    | some i :: slots,actual :: args =>
      match literal? actual with
      | some v => (i,v) :: collect literal? slots args
      | none => collect literal? slots args
    | none :: slots,_ :: args => collect literal? slots args
    | _,_ => []

/-- Resolve each site's eligible inputs once. Each tuple stores only
    slots with known values, in ascending formal order. -/
def CallIndex.rows (index : CallIndex) (q : CheckedProc) (requireKnown : Bool := false)
    (known : SharedInputs := {}) : List (Site × Arguments) := Id.run do
  let sites := index.sites.getD q.decl.name []
  if sites.isEmpty then return []
  let packed := q.decl.args.any (fun s => s.live && (s.ty matches .integer _)) &&
    q.code.any (· matches .step (.bin (.lanes ..) ..) ..)
  let positions := q.decl.args.mapIdx fun i slot =>
    if slot.live && ((slot.ty matches .word) || (packed && (slot.ty matches .integer _))) then some i else none
  let mut rows := []
  for site in sites do
    let args := site.formals positions known
    if requireKnown && args.isEmpty then return []
    rows := (site,args) :: rows
  return rows.reverse

private def commonArgs : Arguments → Arguments → Arguments
  | (i,x) :: xs,(j,y) :: ys =>
    if i < j then commonArgs xs ((j,y) :: ys)
    else if i > j then commonArgs ((i,x) :: xs) ys
    else if x == y then (i,x) :: commonArgs xs ys
    else commonArgs xs ys
  | _,_ => []
termination_by xs ys => xs.length + ys.length

def uniform? (rows : List (Site × Arguments)) : Option (Group × Bool) := do
  let (_,first) :: rest := rows | none
  guard (!first.isEmpty)
  let mut shared := first
  let mut more := false
  for (_,args) in rest do
    if args == shared then continue
    more := true
    shared := commonArgs shared args
    guard (!shared.isEmpty)
  return (⟨shared,rows.map Prod.fst,rows.length⟩,more)

/-- Sites run from the latest call to the earliest. The first encounter
    with a tuple fixes its priority when two residuals have equal gains. -/
def groups (rows : List (Site × Arguments)) : List Group := Id.run do
  let mut index : Std.HashMap Arguments Nat := {}
  let mut result : Array Group := #[]
  for (site,args) in rows do
    let (prior,next) := index.getThenInsertIfNew? args result.size
    index := next
    if let some i := prior then
      result := result.modify i fun g => {g with sites := site :: g.sites, count := g.count + 1}
    else result := result.push ⟨args,[site],1⟩
  return result.toList

/-- If there are too many tuples to trial, keep the shared inputs and the
    ones that can immediately resolve a branch in the worker. Calls
    supplying only the shared inputs can keep the general worker. -/
def branchGroups (q : CheckedProc) (rows : List (Site × Arguments)) (shared : Arguments) : List Group := Id.run do
  let mut selectors := Std.HashSet.ofList (shared.map Prod.fst)
  for site in q.graph.sites do
    let .step (.cmp _ a b) yes no := site.instruction | continue
    if yes == no then continue
    match a.value?,b.value? with
    | some (.input i),some (.literal _) | some (.literal _),some (.input i) =>
      selectors := selectors.insert i
    | _,_ => pure ()
  let count := shared.length
  if selectors.size == count then return []
  return groups (rows.filterMap fun (site,args) =>
    let selected := args.filter (selectors.contains ·.1)
    if selected.length == count then none else some (site,selected))

end Vive.Core.ContextCalls
