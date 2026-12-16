-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.DeferredIndex
import Vive.Core.Optimize.CountedAccess.Plan
import Vive.Core.Optimize.Elision.Rows
import Vive.Core.Optimize.Loops.Info

namespace Vive.Core.CountedAccess

private abbrev Cursors (p : CheckedProc) (head : Nat) (body : List Nat) :=
  Std.DHashMap Nat (fun slot => Option (Loops.Cursor p slot head body))

private abbrev IndexCursor (s : Loops.Spine p) := Thunk (Option (Loops.UnitCursor s))

private def coverage? (ranges : StoredWord.Plan p) (spine : Loops.Spine p)
    (site : Site p spine.body) (unit : IndexCursor spine) (cursors : Cursors p spine.head spine.body) :
    Option (Coverage p ranges spine site.pc site.ordinal site.index site.layout) :=
  let strided := fun (slot : Nat) (atSlot : site.index = .reg slot) => do
    let cursor ← if h : slot = spine.index then h.symm ▸ unit.get.map (·.val) else (cursors.get? slot).join
    -- Only a forward step can serve as the width of a whole cell.
    -- The ordered plan fits reverse cursors at the actual field width.
    guard (cursor.stride.toInt64 > 0)
    let phase := (cursor.phases[site.ordinal]?).getD 0
    if fits : phase.toNat + site.layout.bytes ≤ cursor.stride.toNat then
      return Coverage.strided slot atSlot cursor.stride phase cursor.full (cursor.atSite _ _ site.atPC) fits
    none
  let dynamic := match h : site.index with | .lit _ => none | .reg slot => strided slot h
  dynamic.orElse fun _ => match known : ranges.upper? site.pc site.index with
    | some cap => if cap + site.layout.bytes < UInt64.size then some (.fixed cap known) else none
    | none => none

private def worthwhile (fields : List (Field p ranges spine)) : Bool :=
  match fields with
  | [] => false
  | [field] => match field.index,field.coverage with
    | .reg _,.fixed .. | _,.scaled .. | _,.shifted .. => true
    | _,_ => false
  | _ => true

private def sites? (s : Loops.Spine p) : Option (Array (Site p s.body) × Bool × Bool) := do
  let pcs := s.body.toArray
  let mut dynamic := false
  let mut needsScale := false
  let mut sites := #[]
  for h : ordinal in [:pcs.size] do
    let pc := pcs[ordinal]
    have atPC : s.body[ordinal]? = some pc := by simp [pcs,pc]
    match edge : p.code[pc]? with
    | some (.jump _) => pure ()
    | some (.step (.byteLoad _ view index layout) _ _) =>
      sites := sites.push ⟨pc,ordinal,atPC,view,index,layout,.load edge⟩
    | some (.step (.byteStore view index _ layout) _ _) =>
      sites := sites.push ⟨pc,ordinal,atPC,view,index,layout,.store edge⟩
    | some (.step (.bin .mul _ (.reg a) (.reg b)) ..) => dynamic := dynamic || a == s.index || b == s.index
    | some (.step (.cmp ..) ..) | some (.step (.clear ..) ..) => needsScale := true
    | some (.step op ..) => guard (op matches .set .. | .bin .. | .select .. | .call ..)
    | _ => return ← none
  return (sites,dynamic,needsScale)

private def windows? (p : CheckedProc) (s : Loops.Spine p) (unit : IndexCursor s)
    (stable : Loops.Invariants p s.head s.body) :
    Option (List (Window p s)) := do
  let pcs := s.body.toArray
  guard (pcs.any fun pc => p.code[pc]! matches .step (.openWindow ..) ..)
  let stable? ← stable.get
  let cursor := (← unit.get).val
  let mut windows := []
  for h : ordinal in [:pcs.size] do
    let pc := pcs[ordinal]
    have atPC : s.body[ordinal]? = some pc := by simp [pcs,pc]
    match edge : p.code[pc]? with
    | some (.step (.openWindow ⟨dst,view,start,width,some ⟨pitch,rows,index⟩⟩) yes no) =>
      if member : rows = s.limit ∧ index = .reg s.index ∧ (cursor.phases[ordinal]?).getD 0 = 0 then
        let some v := stable? (.reg view) | continue
        let some a := stable? start | continue
        let some n := stable? width | continue
        let some k := stable? pitch | continue
        let same := cursor.atSite ordinal pc atPC
        windows := ⟨pc,ordinal,atPC,view,start,width,pitch,
          ⟨dst,yes,no,by simpa [member.1,member.2.1] using edge⟩,
          v.down,a.down,n.down,k.down,member.2.2 ▸ same⟩ :: windows
    | _ => pure ()
  guard (!windows.isEmpty)
  return windows.reverse

private def ordinaryFields? (p : CheckedProc) (ranges : StoredWord.Plan p) (spine : Loops.Spine p)
    (unit : IndexCursor spine) (stable : Loops.Invariants p spine.head spine.body)
    (sites : Array (Site p spine.body)) (dynamic needsScale : Bool) : Option (List (Field p ranges spine)) := do
  let head := spine.head
  let body := spine.body
  -- Let literal scales participate alongside a dynamic product. Purely
  -- affine spans already have an ordered schedule and merged guards.
  let states := deferredIndex fun _ => products spine
  let stable? ← stable.get
  let scaled := dynamic && sites.any fun site =>
    match (states.get[site.ordinal]?).join with
    | some (.product (.reg i)) => (stable? (.reg i)).isSome
    | some (.shifted first (.reg i)) => (stable? first).isSome && (stable? (.reg i)).isSome
    | _ => false
  guard (scaled || !needsScale)
  let product? := fun (site : Site p body) => show
      Option (Coverage p ranges spine site.pc site.ordinal site.index site.layout) from
    match site.index with
    | .reg slot =>
      match found : (states.get[site.ordinal]?).join with
      | some (.product k) => (stable? k).map fun held => .scaled slot rfl k found held.down
      | some (.shifted origin pitch) => do
        guard scaled
        let first ← stable? origin
        let step ← stable? pitch
        return .shifted slot rfl origin pitch found first.down step.down
      | _ => none
    | .lit _ => none
  let mut cursors : Cursors p head body := {}
  let mut fields := []
  for site in sites do
    let held ← stable? (.reg site.view)
    if scaled then
      if let some proof := product? site then
        fields := ⟨site,held.down,proof⟩ :: fields
        continue
    if let .reg slot := site.index then
      unless slot == spine.index || cursors.contains slot do
        cursors := cursors.insert slot (Loops.Cursor.read? p slot head body)
    let proof ← coverage? ranges spine site unit cursors
    -- A known maximum can dwarf the actual last lane of a runtime
    -- interval. Use the product guard when its scale is available.
    let proof := match proof, spine.limit with
      | .fixed (_+1) _, .reg _ => (product? site).getD proof
      | _,_ => proof
    fields := ⟨site,held.down,proof⟩ :: fields
  guard (worthwhile fields)
  return fields.reverse

/-- Read the unit cursor only when a field, window or indexed row needs it. -/
def Loop.ofSpine? (s : Loops.Spine p) (ranges : StoredWord.Plan p) (r : Loops.Region) : Option (Loop p ranges) := do
  guard (r.contains s.first && !r.contains s.finish)
  guard <| r.members.any fun pc => p.code[pc]! matches .step (.byteLoad ..) .. | .step (.byteStore ..) .. | .step (.openWindow ..) ..
  let body := s.body
  let stable := Loops.Invariants.ofLap p s.head body
  let unit := deferredIndex fun _ => s.unitTrip? stable
  if let some (sites,dynamic,needsScale) := sites? s then
    if let some fields := ordinaryFields? p ranges s unit stable sites dynamic needsScale then
      return ⟨s,(← unit.get).property,fields,[],none,by simp⟩
  else if let some windows := windows? p s unit stable then
    return ⟨s,(← unit.get).property,[],windows,none,by simp⟩
  match ok : IndexedRows.analyze p s.head s.index body stable with
  | none => none
  | some rows =>
    let trip ← unit.get
    let certified ← rows.verify s
    return ⟨s,trip.property,[],[],some rows,fun _ eq => by cases eq; exact ⟨ok,certified.down⟩⟩

end Vive.Core.CountedAccess
