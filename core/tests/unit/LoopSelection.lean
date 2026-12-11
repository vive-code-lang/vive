import Vive.Core.Optimize.Loops.Select

open Vive.Core Vive.Core.Loops

private abbrev Recipe := Implementation (default : CheckedProc) none

private def folded : Recipe := .linearFold ⟨⟨0,0,1,2,.lit 4,.call "table",.replay⟩,#[],0⟩

private def offer (entry : Nat) (recipe : Recipe) (members : List Nat)
    (work : Nat) (growth : Int := 0) : Offer (default : CheckedProc) none :=
  ⟨entry,recipe,members.toArray,{scalar := {arithmetic := work}, addedInstructions := growth},0⟩

-- Two cheaper child schedules together beat the more expensive outer choice.
private def children := #[
  offer 0 folded [0,1,2,3] 7,
  offer 0 (.ordered default) [0,1] 4,
  offer 2 (.counterCycle (.jump 0)) [2,3] 4]
private def picked := (Selector.prepare (Array.range 4) children).choose .speed
#guard picked.kindAt? 0 == some .ordered && picked.kindAt? 2 == some .counterCycle
#guard picked.dispositionAt 0 == .overlap && picked.covered 3
#guard picked.coveringEntry? 3 == some 2 && (picked.offerAt? 3).isNone

-- A fused candidate competes against its children; target and size choices use
-- the same eligible operations with different costs and capabilities.
private def fused := Selector.prepare (Array.range 4) (children.push (offer 0 folded [0,1,2,3] 10 3))
#guard (fused.choose .speed).kindAt? 0 == some .linearFold
#guard (fused.choose .size).kindAt? 0 == some .ordered
#guard (fused.choose .speed (fun o => o.kind != .linearFold)).dispositionAt 3 == .unavailable

-- An oversized clone cannot displace a legal compact alternative at the same entry.
private def expensive := (Selector.prepare (Array.range 2)
  #[offer 0 folded [0,1] 100 9, offer 0 (.ordered default) [0,1] 5 1] {growthBytes := some 8}).choose .speed
#guard expensive.dispositionAt 0 == .budget
#guard expensive.kindAt? 0 == some .ordered


-- Independent clones share one procedure-wide budget. The best affordable
-- combination can require the smaller alternative in the first region.
private def choices := #[offer 0 folded [0] 8 4, offer 0 (.counterCycle (.jump 0)) [0] 7 2,
                         offer 1 (.ordered default) [1] 6 2]
private def budgeted := (Selector.prepare (Array.range 2) choices {growthBytes := some 16}).choose .speed
#guard budgeted.kindAt? 0 == some .counterCycle && budgeted.kindAt? 1 == some .ordered

private def batch : Cost := {scalar := {loads := 1}, grouped := {loads := 1},
                             entry := {branches := 4}, lanes := 4}
#guard batch.quote.breakEven == some 8
#guard ({batch with trips := some 4}.quote.score < 0) && ({batch with trips := some 8}.quote.score > 0)

-- A copy with a bounded endpoint transfer can pay for setup before the
-- second full group. Its profitable short tail stays visible to selection.
private def endpoints : Cost := {batch with tailWork := .fixed {loads := 1}}
#guard ({endpoints with trips := some 7}.quote.score > 0) && ({batch with trips := some 7}.quote.score < 0)
#guard endpoints.quote.breakEven == some 7

-- A direct map's remaining laps also remove the scalar checks.
private def direct : Cost := { batch with
  scalar := {loads := 2}, entry := {branches := 8}, tailWork := .perLap {loads := 1} }
#guard direct.quote.breakEven == some 6
#guard ({direct with trips := some 5}.quote.score == 0) && ({direct with trips := some 6}.quote.score > 0)

-- Two schedules at the same entry keep distinct guards. A schedule
-- with a known trip needs none, even when its quoted break-even is positive.
private def sameEntry := (Selector.prepare #[0] #[
  { (offer 0 (.ordered default) [0] 0) with cost := batch },
  { (offer 0 folded [0] 0) with cost := direct },
  { (offer 0 folded [0] 0) with cost := {batch with trips := some 8} }]).choose .speed
#guard sameEntry.minimumTrips 0 == 6 && sameEntry.minimumTripsFor 0 == 8 && sameEntry.minimumTripsFor 2 == 0

-- Failed speculation and the actually replayed prefix have different costs.
-- The first trace commits 32 groups. The second refuses in its first lap
-- every time, so the grouped candidate loses even with the same entry count.
private def checkedBatch : Cost := {batch with recovery := {loads := 4}, dispatch := {branches := 1}}
#guard (checkedBatch.quoteHistory {} ⟨8,8,32,0,0,0⟩).observedWork == some (128,72)
#guard (checkedBatch.quoteHistory {} ⟨8,8,0,8,8,0⟩).observedWork == some (8,56)

-- A lookup table uses deployment bytes even if its compact loop fits the
-- normal instruction expansion budget.
private def tabular : Offer (default : CheckedProc) none := { (offer 0 folded [0] 4) with
  cost := {scalar := {arithmetic := 4}, constantBytes := 1024} }
private def tablePrices := Selector.prepare #[0] #[tabular]
#guard (tablePrices.choose .speed).kindAt? 0 == some .linearFold
#guard (tablePrices.choose .size).kindAt? 0 == none
#guard ((Selector.prepare #[0] #[tabular] {growthBytes := some 1000}).choose .speed).dispositionAt 0 == .budget
