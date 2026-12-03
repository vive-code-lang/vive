-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Motion.Plan
import Vive.C.Scalar.Ordered.Discovery

/-! Infer candidate control coordinates and facts from the labels
    of the two actual C functions. The identifiers guide discovery.
    Validation of the operations and every edge justifies a match. -/
namespace Vive.C.Scalar.Motion

private def ordinary (cold : Worker) (pc : String) : String := Id.run do
  if let [_,id] := pc.splitOn "_motion_first_" then return "L" ++ id
  if let [_,id] := pc.splitOn "_motion_lap_" then return "L" ++ id
  if let some p := Ordered.Site.read pc then return p.original
  if (cold.fetch pc).isSome then return pc
  return Peeling.originalLabel pc

private def jumps (pc : String) :=
  pc.endsWith "_motion_init" || pc.endsWith "_motion_advance" ||
  (Ordered.Site.read pc).any fun s => s.header == "L" ++ s.index

def coordinate (hot cold : Worker) (pc : String) :=
  match hot.fetch pc with
  | none => ""
  | some (.transfer f) => ordinary cold (if jumps pc then f.next else pc)
  | _ => ordinary cold pc

private structure Region where
  stem : String
  at_ : String
  memos : List Memo
  ordered : Option Ordered.Front

private def Region.keys (r : Region) :=
  (r.ordered.toList.flatMap fun f => [f.clock.lap,f.clock.laps]) ++ r.memos.map Memo.key

private def Region.args (r : Region) :=
  r.ordered.toList.flatMap Ordered.Front.operands ++ r.memos.flatMap (sources ·.expr)

private def initializers (w c : Worker) : List Region :=
  w.blocks.filterMap fun (pc,b) => do
    let .transfer f := b | none
    if let [stem,"init"] := pc.splitOn "_motion_" then
      return ⟨stem,pc,f.body.filterMap Memo.read,none⟩
    let (scope,start) ← Ordered.Front.identify w c f
    return ⟨scope.stem,pc,start.init.filterMap Memo.read,some start⟩

private def owner (pc : String) : Option String := do
  if let some s := Ordered.Site.read pc then return s.stem
  let [stem,phase] := pc.splitOn "_motion_" | none
  guard (phase.startsWith "lap_" || phase == "advance")
  return stem

private structure Recording where
  saved : Requests Memo := {}
  fronts : Std.HashMap String Ordered.Front := {}
  times : Std.HashMap String Ordered.Mark := {}

private def recorded (w : Worker) (regions : List Region) : Recording := Id.run do
  let mut states : Requests Memo := {}
  let mut clocks : Std.HashMap String Ordered.Mark := {}
  let mut out : Recording := {}
  for r in regions do
    states := states.insert r.stem r.memos
    if let some intro := r.ordered then
      clocks := clocks.insert r.stem ⟨intro.clock,.body⟩
      out := {out with fronts := out.fronts.insert r.at_ intro}
  for (pc,b) in w.blocks do
    let some stem := owner pc | continue
    let prev := states.getD stem []
    out := {out with saved := out.saved.insert pc prev}
    if let some m := clocks[stem]? then
      let phase := if pc.endsWith ".for" then .test else m.phase
      out := {out with times := out.times.insert pc ⟨m.clock,phase⟩}
      if Ordered.update? b == some (bump m.clock.index m.clock.stride) then
        clocks := clocks.insert stem ⟨m.clock,.advanced⟩
    if (Ordered.update? b).isSome then
      let changed := prev.map fun m => (rebase? w.address {saved := prev} b m).getD m
      states := states.insert stem changed
  return out

def propose (h c : Worker) (offer : Providers := unavailable) : Plan :=
  let regions := initializers h c
  let all := regions.flatMap Region.memos
  let keys := regions.flatMap Region.keys
  let seeds := regions.map fun r => (r.at_,(r.args.filter (!keys.contains ·)).eraseDups)
  let inputs := requirements h (defines offer h) seeds
  let out := recorded h regions
  let copies := copyRequests h all
  { offer,keys,need := fun pc => ⟨inputs.getD pc [],out.saved.getD pc [] ++ copies.getD pc []⟩,
    label := coordinate h c,time := fun pc => out.times[pc]?,front := fun pc => out.fronts[pc]? }

private def zone (pc : String) : Option String :=
  if pc.endsWith "_advance" || pc.endsWith "_next" || pc.endsWith ".for" then none else owner pc

private def assumptions (w : Worker) (p : Plan) : Requests Memo := Id.run do
  let mut result : Requests Memo := {}
  for (pc,b) in w.blocks do
    let some f := p.front pc | continue
    let .transfer g := b | continue
    let some stem := owner g.next | continue
    result := result.insert stem (f.guard.before.filterMap Fixed.claim)
  return result

private def candidates (w : Worker) (need : String → Need) : Std.HashSet String := Id.run do
  let mut result := ({} : Std.HashSet String).insert w.entry
  for (pc,b) in w.blocks do
    for next in Peeling.edges b do
      if !(need pc).rejects b next then result := result.insert next
  return result

def Plan.enrich (p : Plan) (w : Worker) : Plan :=
  let guards := assumptions w p
  let present := fun pc =>
    let n := p.need pc
    let extra := (owner pc).elim [] (guards.getD · [])
    {n with saved := n.saved ++ extra}
  let locals := bindings w zone present (fun pc b => Ordered.bounded? (p.time pc) w b)
  let need := fun pc =>
    let n := present pc
    {n with saved := n.saved ++ locals.getD pc []}
  let reached := candidates w need
  {p with need,possible := reached.contains}

end Vive.C.Scalar.Motion
