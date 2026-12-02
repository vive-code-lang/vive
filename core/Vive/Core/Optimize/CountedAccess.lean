import Vive.Core.Optimize.Loops.Info
import Vive.Core.Optimize.Loops.Lap
import Vive.Core.Optimize.Elision.Rows
import Vive.Core.StoredWordPlan

namespace Vive.Core.CountedAccess

inductive Need where
  | extent (view bytes : Nat)
  | cursor (view index stride : Nat)
  deriving BEq

/-- The offset at a field and the increment across a full lap are measured on
    original control-flow edges. Both sums use Core's wrapping word arithmetic. -/
inductive Coverage (p : CheckedProc) (ranges : StoredWord.Plan p) (head : Nat) (body : List Nat)
    (pc ordinal : Nat) (index : Arg) (layout : ByteLayout) where
  | fixed (cap : Nat) (known : ranges.upper? pc index = some cap)
  | strided (slot : Nat) (atSlot : index = .reg slot) (stride phase : UInt64)
      (lap : Loops.Advances p slot head body stride) (before : Loops.Advances p slot pc (body.take ordinal) phase)
      (fits : phase.toNat + layout.bytes ≤ stride.toNat)

inductive Source (p : CheckedProc) (pc view : Nat) (index : Arg) (layout : ByteLayout) : Prop where
  | load : p.code[pc]? = some (.step (.byteLoad dst view index layout) yes no) → Source p pc view index layout
  | store : p.code[pc]? = some (.step (.byteStore view index value layout) yes no) → Source p pc view index layout

structure Site (p : CheckedProc) (body : List Nat) where
  pc : Nat
  ordinal : Nat
  atPC : body[ordinal]? = some pc
  view : Nat
  index : Arg
  layout : ByteLayout
  source : Source p pc view index layout

structure Field (p : CheckedProc) (ranges : StoredWord.Plan p) (head : Nat) (body : List Nat)
    extends Site p body where
  stable : Loops.keeps p view head body = true
  coverage : Coverage p ranges head body pc ordinal index layout

def Field.need (f : Field p ranges head body) : Need :=
  match f.coverage with
  | .fixed cap _ => .extent f.view (cap+f.layout.bytes)
  | .strided slot _ stride .. => .cursor f.view slot stride.toNat

structure Loop (p : CheckedProc) (ranges : StoredWord.Plan p) extends Loops.Spine p where
  trip : Loops.UnitTrip toSpine
  fields : List (Field p ranges head toSpine.body)
  rows : Option IndexedRows.Plan := none
  checked : ∀ r, rows = some r → IndexedRows.analyze p head index toSpine.body = some r ∧ r.Checked toSpine

private abbrev Cursors (p : CheckedProc) (head : Nat) (body : List Nat) :=
  Std.DHashMap Nat (fun slot => Option (Loops.Cursor p slot head body))

private def coverage? (ranges : StoredWord.Plan p) (site : Site p body) (cursors : Cursors p head body) :
    Option (Coverage p ranges head body site.pc site.ordinal site.index site.layout) :=
  let strided := fun (slot : Nat) (atSlot : site.index = .reg slot) => do
    let cursor ← (cursors.get? slot).join
    let phase := (cursor.phases[site.ordinal]?).getD 0
    if fits : phase.toNat + site.layout.bytes ≤ cursor.stride.toNat then
      return Coverage.strided slot atSlot cursor.stride phase cursor.full (cursor.atSite _ _ site.atPC) fits
    none
  let dynamic := match h : site.index with | .lit _ => none | .reg slot => strided slot h
  dynamic.orElse fun _ => match known : ranges.upper? site.pc site.index with
    | some cap => if cap + site.layout.bytes < UInt64.size then some (.fixed cap known) else none
    | none => none

private def worthwhile (fields : List (Field p ranges head body)) : Bool :=
  match fields with
  | [] => false
  | [field] => match field.index,field.coverage with
    | .reg _,.fixed .. => true
    | _,_ => false
  | _ => true

private def sites? (p : CheckedProc) (body : List Nat) : Option (Array (Site p body)) := do
  let pcs := body.toArray
  let mut sites := #[]
  for h : ordinal in [:pcs.size] do
    let pc := pcs[ordinal]
    have atPC : body[ordinal]? = some pc := by simp [pcs,pc]
    match edge : p.code[pc]? with
    | some (.jump _) => pure ()
    | some (.step (.byteLoad _ view index layout) _ _) =>
      sites := sites.push ⟨pc,ordinal,atPC,view,index,layout,.load edge⟩
    | some (.step (.byteStore view index _ layout) _ _) =>
      sites := sites.push ⟨pc,ordinal,atPC,view,index,layout,.store edge⟩
    | some (.step op ..) => guard (op matches .set .. | .bin .. | .select .. | .call ..)
    | _ => return ← none
  return sites

private def ordinaryFields? (p : CheckedProc) (ranges : StoredWord.Plan p) (head : Nat)
    (body : List Nat) : Option (List (Field p ranges head body)) := do
  let sites ← sites? p body
  let mut views : Std.DHashMap Nat (fun v => PLift (Loops.keeps p v head body = true)) := {}
  let mut cursors : Cursors p head body := {}
  let mut fields := []
  for site in sites do
    let (held,extended) ← match views.get? site.view with
      | some held => some (held,views)
      | none =>
        if stable : Loops.keeps p site.view head body = true then
          some (PLift.up stable,views.insert site.view ⟨stable⟩)
        else none
    views := extended
    if let .reg slot := site.index then
      unless cursors.contains slot do cursors := cursors.insert slot (Loops.Cursor.read? p slot head body)
    fields := ⟨site,held.down,← coverage? ranges site cursors⟩ :: fields
  guard (worthwhile fields)
  return fields.reverse

def Loop.ofSpine? (s : Loops.Spine p) (ranges : StoredWord.Plan p) (r : Loops.Region)
    (unit : Thunk (Option (PLift (Loops.UnitTrip s)))) : Option (Loop p ranges) := do
  guard (r.contains s.first && !r.contains s.finish)
  guard <| r.members.any fun pc => p.code[pc]! matches .step (.byteLoad ..) .. | .step (.byteStore ..) ..
  let trip ← unit.get
  let body := s.body
  if let some fields := ordinaryFields? p ranges s.head body then return ⟨s,trip.down,fields,none,by simp⟩
  match ok : IndexedRows.analyze p s.head s.index body with
  | none => none
  | some rows =>
    let certified ← rows.verify s
    return ⟨s,trip.down,[],some rows,fun _ eq => by cases eq; exact ⟨ok,certified.down⟩⟩

end Vive.Core.CountedAccess
