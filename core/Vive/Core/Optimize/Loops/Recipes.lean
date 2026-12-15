-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Selection
import Vive.Core.Optimize.Loops.Info
import Vive.Core.Optimize.Versions
import Vive.Core.Optimize.CounterCycles
import Vive.Core.Optimize.CountedAccess
import Vive.Core.Optimize.BoundedCopy

namespace Vive.Core.Loops

abbrev Recipes (p : CheckedProc) (stored : StoredWord.Plan p) := Array (Offer p stored)

private def offer (info : Info p) (pc : Nat) (implementation : Implementation p stored) (cost : Cost) : Offer p stored :=
  {entry := pc, implementation, members := info.membersAt pc, cost}

private def scanOffer (info : Info p) (pc : Nat) (scan : Optimizer.PrefixScan p) : Offer p stored :=
  let members := info.membersAt pc
  let scalar := match scan with
    | .masked _ => {loads := 1, branches := 2}
    | _ => Work.region p members
  let cost : Cost := match scan with
    | .masked _ =>
      {scalar, grouped := {loads := 1, branches := 1},
       entry := {branches := 1}, lanes := 8, addedInstructions := 2}
    | .equalFields _ =>
      {scalar, grouped := {loads := 2, arithmetic := 1, branches := 1},
       entry := {branches := 3}, lanes := 8, addedInstructions := 5}
    | .literal _ =>
      {scalar, grouped := {loads := 2, branches := 1},
       entry := {branches := 3, calls := 1}, lanes := 8, addedInstructions := 3}
    | .packed s =>
      {scalar, grouped := {loads := 1, arithmetic := 2, branches := 1},
       entry := {branches := 3}, lanes := s.lanes, addedInstructions := 9}
    | .predicate s =>
      let width := match s.predicate with
        | .atom ⟨.eq,_,_,false⟩ => 16
        | .atom ⟨.eq,_,_,true⟩ => if (s.byteRun? (info.atHeader? pc)).isSome then 16 else 1
        | _ => if s.predicate.isAscii then 8 else 1
      {scalar, grouped := {loads := 1, arithmetic := s.predicate.bounds.length, branches := 1},
       entry := {branches := 2}, lanes := width, addedInstructions := 4}
  {entry := pc, implementation := .scan scan, members, cost}

/-- Price a match at the checked instruction that supplies its witness.
    Keep families in selection order because the first offer wins a tie. -/
private def appendPatterns (info : Info p) (sites : Array Nat)
    (offers : Array (Offer p stored)) : Array (Offer p stored) := Id.run do
  let mut offers := offers
  -- Carry one array through the site scan. Each family keeps its original key and priority.
  let (loops,masked,fields,packed,predicates) := (0,1,2,3,4)
  let mut groups := Array.replicate 5 ({} : Std.HashMap Nat (Offer p stored))
  let move : Cost := {scalar := {loads := 1, stores := 1, branches := 1}, entry := {calls := 1}}
  for pc in sites do
    let ins := p.code[pc]!
    if ins matches .step (.byteStore _ (.reg _) _ _) .. then
      if let some row := RepeatedStores.find? p pc then
        groups := add groups loops (offer info pc (.repeatStore row)
          {scalar := {stores := 1, branches := 1}, grouped := {stores := 1}, lanes := 8})
      continue
    let .step (.cmp cmp first _) yes no := ins | continue
    if let some ⟨(_,_,_), test⟩ := (p.zeroBranch? pc).attach then
      if let some row := ShiftRuns.find? test then
        groups := add groups loops (offer info pc (.countShifts row)
          {scalar := {arithmetic := 2, branches := 1}, entry := {arithmetic := 1}})
      else if let some row := ByteMoveRuns.find? test then
        groups := add groups loops (offer info pc (.move row) move)
    let .reg _ := first | continue
    match cmp with
    | .lt =>
      if let some row := PackedPredicate.plan? p pc then
        groups := add groups packed (scanOffer info pc (.packed row))
      if let some row := ExchangeRuns.find? p pc then
        groups := add groups loops (offer info pc (.exchange row) move)
      if let some row := BoundedCopy.find? p pc then
        offers := offers.push (offer info pc (.copy ⟨pc,row⟩)
          {scalar := {loads := 1, stores := 1, branches := 2}, grouped := {loads := 1, stores := 1}
           entry := {branches := 2, calls := 1}, lanes := 8, addedInstructions := 3})
    | .eq => pure ()
    | .le => continue
    if let some row := EqualFields.prefix? p pc (if cmp matches .lt then yes else no) then
      let offer : Offer p stored := scanOffer info pc (.equalFields row)
      -- The prefix helper itself uses scalar reads below one word.
      let short := row.loop.latch.bound.limits.any fun n => (stored.upper? pc n).any (· < offer.cost.lanes)
      if !short || row.order?.isSome then groups := add groups fields offer
    let some src := ByteScan.Source.read? p pc | continue
    if let some row := BytePredicates.plan? p src then
      groups := add groups predicates (scanOffer info pc (.predicate row))
    if let some row := BytePredicateRun.plan? p src then
      groups := groups.modify masked (·.insertIfNew row.latch (scanOffer info row.latch (.masked row)))
  for family in groups do
    offers := family.fold (fun rows _ row => rows.push row) offers
  return offers
where
  add (groups : Array (Std.HashMap Nat (Offer p stored))) i (row : Offer p stored) :=
    groups.modify i (·.insert row.entry row)

private def lapOffers (p : CheckedProc) (stored : StoredWord.Plan p) (info : Info p) :
    Array (Offer p stored) := Id.run do
  let mut counted := #[]
  for r in info.regions do
    let some spine := Spine.read? p r | continue
    if let some row := CountedAccess.Loop.ofSpine? spine stored r then
      let reads := row.fields.length + (row.rows.map (·.reads.length)).getD 0 + row.windows.length
      let extra := if row.adjacent?.isSome then 1 else 0
      -- The two linear copies of a shifted lap fall through at its
      -- unconditional jumps. Charge the steps retained in each copy.
      let steps := if row.fieldPitches?.isSome then row.body.countP fun pc => p.code[pc]! matches .step ..
        else row.body.length
      counted := counted.push (offer info row.head (.fitted row)
        {scalar := {branches := reads+1}, entry := {branches := reads+extra}, addedInstructions := (1+extra)*steps})
  return counted

/-- Price the operations, control transfers and cloned sites changed by each
    recipe. Unchanged scalar work cancels from the comparison. -/
def Recipes.plan (info : Info p) (facts : Array (Facts p)) (slots : Thunk (SlotTable p))
    (proved : Nat → Bool) (stored : StoredWord.Plan p)
    (procedures : Thunk (Std.HashMap String CheckedProc) := Thunk.pure {}) : Recipes p stored := Id.run do
  let sites := info.cyclicPCs
  if sites.isEmpty then return #[]
  let mut offers := lapOffers p stored info
  for (row,index) in (Optimizer.loopVersions info facts slots proved).zipIdx do
    let elided := row.region.pcs.countP row.unchecked
    let tests := match row.guard with | .iteration g => g.owners.length+1 | .entry _ => 2
    let cost : Cost := {scalar := {branches := elided}, entry := {branches := tests}, addedInstructions := row.region.pcs.size}
    offers := offers.push ⟨row.header,.version row,row.region.pcs.push row.header,cost,index⟩
  offers := appendPatterns info sites offers
  for r in info.regions do
    if let some scan := TableScans.comparison? procedures p r.header then
      offers := offers.push (scanOffer info r.header (.literal scan))
  let cycles := CounterCycles.analyze p sites
  unless cycles.isEmpty do
    for pc in [:p.code.size] do
      if let .step op yes no := p.code[pc]! then
        if let some rewrite := cycles.rewrite? pc op yes no then
          offers := offers.push ⟨pc,.counterCycle rewrite,#[pc],
            {scalar := {arithmetic := 1}, addedInstructions := -1},0⟩
  return offers

end Vive.Core.Loops
