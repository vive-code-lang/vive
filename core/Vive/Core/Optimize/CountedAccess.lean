import Vive.Core.Optimize.Loops.Info
import Vive.Core.Optimize.Loops.Lap
import Vive.Core.Optimize.Elision.Rows
import Vive.Core.StoredWordPlan
import Vive.Core.Optimize.Loops.Lanes.Expression

namespace Vive.Core.CountedAccess

inductive Need where
  | extent (view bytes : Nat)
  | cursor (view index stride : Nat)
  | product (view width : Nat) (limit stride : Arg)
  | series (view : Nat) (start width pitch rows : Arg)
  deriving BEq, Hashable

/-- A byte index can be the bare counter product or that product translated
    by a loop-invariant origin. -/
inductive Address where
  | source (arg : Arg)
  | counter
  | product (pitch : Arg)
  | shifted (origin pitch : Arg)
  deriving Inhabited, BEq

/-- Track products of the original lap counter with an invariant candidate. -/
structure Products (narrow : Bool := false) where
  counter : Bool := true
  scales : Std.HashMap Nat Address := {}
  deriving Inhabited

def Products.factor (index : Nat) (a b : Arg) : Option Arg :=
  if a = .reg index then some b else if b = .reg index then some a else none

def Products.part (s : Products narrow) (index : Nat) (a : Arg) : Address :=
  match a with
  | .reg slot =>
    if slot = index then .counter
    else match s.scales[slot]? with
      | some term => term
      | none => .source a
  | .lit _ => .source a

def Address.times : Address → Address → Option Address
  | .counter, .source k | .source k, .counter => some (.product k)
  | _, _ => none

def Address.plus : Address → Address → Option Address
  | .product k, .source origin | .source origin, .product k => some (.shifted origin k)
  | _, _ => none

def Products.assignment (s : Products narrow) (index : Nat) : Op → Option Address
  | .bin .mul _ a b => (s.part index a).times (s.part index b)
  | .bin .add _ a b => (s.part index a).plus (s.part index b)
  | .bin .band _ a (.lit mask) =>
    if narrow = true ∧ mask = 0xffffffff then some (s.part index a) else none
  | _ => none

def Products.next (index : Nat) (state : Products narrow) : Option Instr → Products narrow
  | some (.jump _) => state
  | some (.step op ..) =>
    match Range.writtenSlots true op with
    | some [] => state
    | some [d] =>
      let scales := match state.assignment index op with
        | some k => if state.counter then state.scales.insert d k else state.scales.erase d
        | none => state.scales.erase d
      ⟨state.counter && index != d,scales⟩
    | _ => ⟨false,{}⟩
  | _ => ⟨false,{}⟩

def Products.observe (index : Nat) (s : Products narrow) : Option Instr → Option Address
  | some (.step (.byteLoad _ _ (.reg i) _) ..) | some (.step (.byteStore _ (.reg i) ..) ..) => s.scales[i]?
  | some (.step (.bin .mulHi _ a b) ..) => if s.counter then (factor index a b).map Address.product else none
  | some (.step (.bin .band _ a (.lit _)) ..) => if narrow && s.counter then some (s.part index a) else none
  | _ => none

def Products.scan (p : CheckedProc) (index : Nat) (state : Products narrow) : List Nat → List (Option Address)
  | [] => []
  | pc::rest =>
    let ins := p.code[pc]?
    let factor := state.observe index ins
    factor :: scan p index (state.next index ins) rest

def products (spine : Loops.Spine p) (narrow := false) :=
  (Products.scan p spine.index ({} : Products narrow) spine.body).toArray

/-- The offset at a field and the increment across a full lap are measured on
    original control-flow edges. Both sums use Core's wrapping word arithmetic. -/
inductive Coverage (p : CheckedProc) (ranges : StoredWord.Plan p) (spine : Loops.Spine p)
    (pc ordinal : Nat) (index : Arg) (layout : ByteLayout) where
  | fixed (cap : Nat) (known : ranges.upper? pc index = some cap)
  | strided (slot : Nat) (atSlot : index = .reg slot) (stride phase : UInt64)
      (lap : Loops.Advances p slot spine.head spine.body stride) (before : Loops.Advances p slot pc (spine.body.take ordinal) phase)
      (fits : phase.toNat + layout.bytes ≤ stride.toNat)
  | scaled (slot : Nat) (atSlot : index = .reg slot) (scale : Arg)
      (product : ((products spine)[ordinal]?).join = some (.product scale))
      (stable : Loops.keepsArg p spine.head spine.body scale)
  | shifted (slot : Nat) (atSlot : index = .reg slot) (origin pitch : Arg)
      (located : ((products spine)[ordinal]?).join = some (.shifted origin pitch))
      (first : Loops.keepsArg p spine.head spine.body origin)
      (stable : Loops.keepsArg p spine.head spine.body pitch)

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

structure Field (p : CheckedProc) (ranges : StoredWord.Plan p) (spine : Loops.Spine p)
    extends Site p spine.body where
  stable : Loops.keeps p view spine.head spine.body = true
  coverage : Coverage p ranges spine pc ordinal index layout

def Field.need (f : Field p ranges spine) : Need :=
  match f.coverage with
  | .fixed cap _ => .extent f.view (cap+f.layout.bytes)
  | .scaled _ _ scale .. => .product f.view f.layout.bytes spine.limit scale
  | .shifted _ _ origin pitch .. => .series f.view origin (.lit f.layout.bytes.toUInt64) pitch spine.limit
  | .strided slot _ stride .. => .cursor f.view slot stride.toNat

/-- The member index still equals the tested counter when this window
    opens. Only the backing descriptor stays fixed, not the bytes it names. -/
structure Window (p : CheckedProc) (spine : Loops.Spine p) where
  pc : Nat
  ordinal : Nat
  atPC : spine.body[ordinal]? = some pc
  view : Nat
  start : Arg
  width : Arg
  pitch : Arg
  source : ∃ dst yes no, p.code[pc]? = some (.step
    (.openWindow ⟨dst,view,start,width,some ⟨pitch,spine.limit,.reg spine.index⟩⟩) yes no)
  stableView : Loops.keeps p view spine.head spine.body
  stableStart : Loops.keepsArg p spine.head spine.body start
  stableWidth : Loops.keepsArg p spine.head spine.body width
  stablePitch : Loops.keepsArg p spine.head spine.body pitch
  sameIndex : Loops.Advances p spine.index pc (spine.body.take ordinal) 0

def Window.need (w : Window p spine) : Need :=
  .series w.view w.start w.width w.pitch spine.limit

structure Loop (p : CheckedProc) (ranges : StoredWord.Plan p) extends Loops.Spine p where
  trip : Loops.UnitTrip toSpine
  fields : List (Field p ranges toSpine)
  windows : List (Window p toSpine) := []
  rows : Option IndexedRows.Plan := none
  checked : ∀ r, rows = some r → IndexedRows.analyze p head index toSpine.body = some r ∧ r.Checked toSpine

def Field.scale? (f : Field p ranges spine) : Option Arg :=
  match f.coverage with
  | .scaled _ _ k .. => some k
  | _ => none

def Loop.needs (l : Loop p ranges) : List Need := Id.run do
  let mut seen : Std.HashSet Need := {}
  let mut needs := []
  for need in l.fields.map Field.need ++ l.windows.map Window.need do
    if seen.contains need then continue
    seen := seen.insert need
    needs := need :: needs
  return needs.reverse

/-- A word reduction over a strided cell can also run on adjacent cells.
    The dynamic product is the only footprint of the copied lap. -/
def Loop.reductionStride? (loop : Loop p stored) : Option (Arg × Nat) := do
  guard (loop.rows.isNone && loop.windows.isEmpty)
  let [field] := loop.fields | none
  let .product _ width _ (.reg stride) := field.need | none
  let .step (.byteLoad item ..) next _ := p.code[field.pc]! | none
  let .step (.bin op dst (.reg left) (.reg right)) .. := p.code[next]! | none
  guard ((Loops.Lanes.Combine.ofBin? op).isSome && dst != item)
  guard ((left == dst && right == item) || (right == dst && left == item))
  return (.reg stride,width)

/-- A lap using shifted fields may also touch adjacent cells. When every
    field pitch equals its own width, native compilers can coalesce the stores. -/
def Loop.fieldPitches? (loop : Loop p stored) : Option (List (Arg × Nat)) := do
  guard (loop.fields.any fun f => f.coverage matches .shifted ..)
  guard (loop.fields.any fun f => p.code[f.pc]! matches .step (.byteStore ..) ..)
  let mut widths : Std.HashMap Nat Nat := {}
  let mut pitches := []
  for field in loop.fields do
    let width := field.layout.bytes
    let pitch ← match field.coverage with
      | .scaled _ _ k .. | .shifted _ _ _ k .. => some k
      | .strided _ _ k .. => some (.lit k)
      | _ => none
    match pitch with
    | .lit n => guard (n.toNat == width)
    | .reg i =>
      match widths[i]? with
      | some w => guard (w == width)
      | none =>
        widths := widths.insert i width
        pitches := (pitch,width) :: pitches
  guard (!pitches.isEmpty)
  return pitches

def Loop.adjacent? (loop : Loop p stored) : Option (List (Arg × Nat)) :=
  (loop.reductionStride?.map fun x => [x]) <|> loop.fieldPitches?

/-- One flag per instruction in the successful spine. Consulted only on
    high-word multiplications when rendering a guarded copy. -/
def Loop.fittedProducts (l : Loop p ranges) : Array Bool :=
  let scales := Std.HashSet.ofList (l.fields.filterMap Field.scale?)
  if scales.isEmpty then #[] else (products l.toSpine).map fun k => match k with
    | some (.product q) => scales.contains q
    | _ => false

private abbrev Cursors (p : CheckedProc) (head : Nat) (body : List Nat) :=
  Std.DHashMap Nat (fun slot => Option (Loops.Cursor p slot head body))

private def coverage? (ranges : StoredWord.Plan p) (spine : Loops.Spine p)
    (site : Site p spine.body) (cursors : Cursors p spine.head spine.body) :
    Option (Coverage p ranges spine site.pc site.ordinal site.index site.layout) :=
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

private def worthwhile (fields : List (Field p ranges spine)) : Bool :=
  match fields with
  | [] => false
  | [field] => match field.index,field.coverage with
    | .reg _,.fixed .. | _,.scaled .. | _,.shifted .. => true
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
    | some (.step op ..) => guard (op matches .set .. | .clear .. | .bin .. | .cmp .. | .select .. | .call ..)
    | _ => return ← none
  return sites

/-- The success footprint bounds both edges. Build the union once, even
    when every access uses a different invariant. -/
private def writes? (p : CheckedProc) (stop : Nat) :
    (pcs : List Nat) → Option {changed : Std.HashSet Nat // ∀ i, i ∉ changed → Loops.keeps p i stop pcs}
  | [] => some ⟨{},by simp [Loops.keeps]⟩
  | pc::tail => do
    let rest ← writes? p stop tail
    match hit : p.code[pc]? with
    | some (.jump _) =>
      return ⟨rest.val,by
        intro i h
        simp [Loops.keeps,FixedGroups.untouched,hit,rest.property i h]⟩
    | some (.step op ..) =>
      match known : Range.writtenSlots true op with
      | some slots =>
        return ⟨rest.val.insertMany slots,by
          intro i h
          simp only [Std.HashSet.mem_insertMany_list,List.contains_iff_mem,not_or] at h
          have keep : Range.preservesSlot i op := by simp [Range.preservesSlot,known,h.2]
          simp only [Loops.keeps,Bool.and_eq_true,rest.property i h.1,and_true,List.all_eq_true]
          intro edge _
          obtain ⟨ds,writes,away⟩ := Range.preservesSlot_on_edge keep edge.2
          simp [FixedGroups.untouched,hit,writes,away]⟩
      | none => none
    | _ => none

private def stableArgs? (p : CheckedProc) (head : Nat) (body : List Nat) :
    Option ((k : Arg) → Option (PLift (Loops.keepsArg p head body k))) := do
  let writes ← writes? p head body
  let occupied := p.occupiedAt head
  return fun (k : Arg) => show Option (PLift (Loops.keepsArg p head body k)) from
    match k with
    | .lit _ => some ⟨rfl⟩
    | .reg i => if h : i ∉ writes.val then
        if occupied i then some ⟨writes.property i h⟩ else none
      else none

/-- A word observed through a low mask advances by a loop-invariant
    step. Every other use of the full word keeps its ordinary result. -/
structure Progression (p : CheckedProc) (spine : Loops.Spine p) where
  pc : Nat
  ordinal : Nat
  atPC : spine.body[ordinal]? = some pc
  dst : Nat
  next : Nat
  mask : UInt64
  small : mask ≤ 0xffffffff
  origin : Arg
  pitch : Arg
  observed : ∃ a no, p.code[pc]? = some (.step (.bin .band dst a (.lit mask)) next no)
  result : ((products spine true)[ordinal]?).join = some (.shifted origin pitch)
  stableOrigin : Loops.keepsArg p spine.head spine.body origin
  stablePitch : Loops.keepsArg p spine.head spine.body pitch

def Loop.progression? (loop : Loop p stored) : Option (Progression p loop.toSpine) := do
  let body := loop.body.toArray
  guard (loop.rows.isNone && body.any fun pc => p.code[pc]! matches .step (.bin .band ..) ..)
  let values := products loop.toSpine true
  guard (values.any fun a => a matches some (.shifted _ (.reg _)))
  let stable? ← stableArgs? p loop.head loop.body
  for h : ordinal in [:body.size] do
    let pc := body[ordinal]
    have located : loop.body[ordinal]? = some pc := by simp [body,pc]
    match edge : p.code[pc]? with
    | some (.step (.bin .band dst a (.lit mask)) yes no) =>
      match found : (values[ordinal]?).join with
      | some (.shifted origin pitch) =>
        if pitch matches .lit _ then continue
        let some x := stable? origin | continue
        let some y := stable? pitch | continue
        if small : mask ≤ 0xffffffff then
          return ⟨pc,ordinal,located,dst,yes,mask,small,origin,pitch,⟨a,no,edge⟩,found,x.down,y.down⟩
      | _ => pure ()
    | _ => pure ()
  none

private def windows? (p : CheckedProc) (s : Loops.Spine p) : Option (List (Window p s)) := do
  let pcs := s.body.toArray
  guard (pcs.any fun pc => p.code[pc]! matches .step (.openWindow ..) ..)
  let stable? ← stableArgs? p s.head s.body
  let cursor ← Loops.Cursor.read? p s.index s.head s.body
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

private def ordinaryFields? (p : CheckedProc) (ranges : StoredWord.Plan p) (spine : Loops.Spine p) :
    Option (List (Field p ranges spine)) := do
  let head := spine.head
  let body := spine.body
  -- Let literal scales participate alongside a dynamic product. Purely
  -- affine spans already have an ordered schedule and merged guards.
  let dynamic := body.any fun pc => match p.code[pc]! with
    | .step (.bin .mul _ (.reg a) (.reg b)) .. => a == spine.index || b == spine.index
    | _ => false
  let sites ← sites? p body
  let states := Thunk.mk fun _ => products spine
  let stable? ← stableArgs? p head body
  let scaled := dynamic && sites.any fun site =>
    match (states.get[site.ordinal]?).join with
    | some (.product (.reg i)) => (stable? (.reg i)).isSome
    | some (.shifted first (.reg i)) => (stable? first).isSome && (stable? (.reg i)).isSome
    | _ => false
  unless scaled do
    guard (!(body.any fun pc => p.code[pc]! matches .step (.cmp ..) .. | .step (.clear ..) ..))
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
      unless cursors.contains slot do cursors := cursors.insert slot (Loops.Cursor.read? p slot head body)
    let proof ← coverage? ranges spine site cursors
    -- A known maximum can dwarf the actual last lane of a runtime
    -- interval. Use the product guard when its scale is available.
    let proof := match proof, spine.limit with
      | .fixed (_+1) _, .reg _ => (product? site).getD proof
      | _,_ => proof
    fields := ⟨site,held.down,proof⟩ :: fields
  guard (worthwhile fields)
  return fields.reverse

def Loop.ofSpine? (s : Loops.Spine p) (ranges : StoredWord.Plan p) (r : Loops.Region)
    (unit : Thunk (Option (PLift (Loops.UnitTrip s)))) : Option (Loop p ranges) := do
  guard (r.contains s.first && !r.contains s.finish)
  guard <| r.members.any fun pc => p.code[pc]! matches .step (.byteLoad ..) .. | .step (.byteStore ..) .. | .step (.openWindow ..) ..
  let trip ← unit.get
  let body := s.body
  if let some windows := windows? p s then return ⟨s,trip.down,[],windows,none,by simp⟩
  if let some fields := ordinaryFields? p ranges s then return ⟨s,trip.down,fields,[],none,by simp⟩
  match ok : IndexedRows.analyze p s.head s.index body with
  | none => none
  | some rows =>
    let certified ← rows.verify s
    return ⟨s,trip.down,[],[],some rows,fun _ eq => by cases eq; exact ⟨ok,certified.down⟩⟩

end Vive.Core.CountedAccess
