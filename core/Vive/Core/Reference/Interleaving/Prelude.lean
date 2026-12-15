-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Result.Bind
import Vive.Core.Reference.Interleaving.Transfers
import Vive.Core.Reference.Interleaving.Objects

/-! Derive the dispatch preconditions from the caller's actual setup. -/
namespace Vive.Core.Reference.Interleaving.Entry
open scoped Vive.Core.Result

/-- Every enclosing input bounds the live descriptor. A field can
    retain its byte position relative to several such inputs. -/
structure Label where
  frame : Nat
  slot : Nat
  coordinate : Coordinate
  deriving Inhabited, DecidableEq

abbrev Bounds := List Label

def Bounds.advance (roots : Bounds) (step : Coordinate) : Bounds :=
  roots.map fun root => {root with coordinate := root.coordinate.after step}

inductive Shape where
  | empty
  | value (d : Data)
  | reference (d : Referent)
  | slice (d : Referent)
  | bytes (origin : Bounds) (write : Bool) (width : Nat)
  | span | owner | opaque | boxed
  deriving Inhabited, DecidableEq

structure Origin where
  editable : Nat → Bool
  slots : Slots
  sizes : Widths

def Origin.valid (o : Origin) (m : Memory) : Prop :=
  Backed o.sizes o.slots m ∧ ∀ i j, ExclusiveAt o.sizes o.slots i j (o.editable i)

abbrev Frames := List Origin

def Frames.valid (o : Frames) (m : Memory) := ∀ f ∈ o, f.valid m

theorem Origin.valid.first (h : Origin.valid o m) : Frames.valid [o] m :=
  fun _ present => (List.mem_singleton.mp present).symm ▸ h

def Bounded (o : Frames) (origins : Bounds) (write : Bool) (width : Nat) (v : ByteView) :=
  origins ≠ [] ∧ ∀ pos ∈ origins, ∃ f parent, o[pos.frame]? = some f ∧
    f.slots[pos.slot]! = some (.byteView parent) ∧ ByteOrigin.Within (extent (f.sizes pos.slot) parent) (extent width v) ∧
    (write = true → f.editable pos.slot) ∧ pos.coordinate.valid parent.start (extent width v)

theorem Bounded.advance {step : Coordinate} (h : Bounded o roots w n v)
    (part : ByteOrigin.Within (extent n v) (extent k x)) (at_ : step.valid v.start (extent k x)) :
    Bounded o (roots.advance step) w k x := by
  refine ⟨by simpa [Bounds.advance] using h.1, fun pos member => ?_⟩
  obtain ⟨old,earlier,rfl⟩ := List.mem_map.mp member
  obtain ⟨_,_,frame,held,within,grant,where_⟩ := h.2 old earlier
  exact ⟨_,_,frame,held,within.then part,grant,Coordinate.follow where_ part at_⟩

theorem Bounded.narrow (h : Bounded o roots w n v) (part : ByteOrigin.Within (extent n v) (extent k x)) :
    Bounded o (roots.advance .unknown) w k x := h.advance part True.intro

theorem Bounded.grow (h : Bounded o roots w n v) (more : o <+: after) : Bounded after roots w n v := by
  obtain ⟨extra,rfl⟩ := more
  refine ⟨h.1,fun pos member => ?_⟩
  obtain ⟨_,_,frame,rest⟩ := h.2 pos member
  exact ⟨_,_,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp frame).1,frame],rest⟩

def Shape.origin? : Shape → Option Bounds
  | .bytes i _ _ => some i
  | _ => none

def Shape.narrow : Shape → Shape
  | .bytes roots w n => .bytes (roots.advance .unknown) w n
  | other => other

def Shape.writable (a : Shape) := a matches .bytes _ true _

def Shape.holds (o : Frames) : Shape → Option Value → Prop
  | .empty, v => v = none
  | .value d, v => ∃ x, v = some x ∧ d.accepts x
  | .reference d, v => d.borrowed v
  | .slice d, v => d.sliced v
  | .bytes i w n, v => ∃ x, v = some (.byteView x) ∧ Bounded o i w n x
  | .span, v => ∃ xs, v = some (.span xs)
  | .owner, v => ∃ id xs, v = some (.owner id xs)
  | .boxed, v => ∃ x, v = some (.record [x])
  | .opaque, v => v.isSome = true ∧ ∀ b, v ≠ some (.byteView b)

abbrev Shapes := Array Shape

def Shape.width : Shape → Nat
  | .bytes _ _ n => n
  | _ => 1

def strides (row : Shapes) : Widths := fun i => row[i]!.width

abbrev Fit (o : Frames) (row : Shapes) (s : Slots) :=
  SlotRelation (Shape.holds o) row s

theorem Shape.holds.grow (h : Shape.holds o a v) (more : o <+: after) : Shape.holds after a v := by
  cases a <;> try exact h
  obtain ⟨view,present,within⟩ := h
  exact ⟨view,present,within.grow more⟩

theorem Fit.grow (fit : Fit o a s) (more : o <+: after) : Fit after a s :=
  ⟨fit.size,fun i => (fit.slot i).grow more⟩

@[inline] def Shape.capture? (c : Shape) :=
  match c with
  | .span | .bytes .. => some c
  | _ => none

/-- The first origin holds the shared byte pool before the formal inputs.
    A helper can read the same interned region without gaining a write grant. -/
def literal (p : Checked) (lit : ByteLiteral) : Option Shape :=
  if p.byteData[lit.region]?.map Array.size = some lit.data.size then
    some (.bytes [⟨0,lit.region,.start⟩] false 1)
  else none

def anyLiteral (p : Checked) (test : ByteLiteral → Bool) :=
  p.procs.any fun q => q.decl.locals.any fun slot => slot.byteLiteral.any test

def Pool (p : Checked) (o : Frames) : Prop :=
  ∀ q ∈ p.procs, ∀ slot ∈ q.decl.locals, ∀ lit shape, slot.byteLiteral = some lit →
    literal p lit = some shape → Shape.holds o shape (initialView #[] (.literal lit))

theorem Pool.grow (h : Pool p o) (more : o <+: after) : Pool p after :=
  fun q here slot local_ b dst ref hit => (h q here slot local_ b dst ref hit).grow more

abbrev initialized (p : Checked) := Copies.known Shape.capture? (literal p)
abbrev locals (p : Checked) := Copies.locals Shape.capture? (literal p) .empty

theorem Fit.enter (h : Fit o a s) (valid : initialized p q a) (pool : Pool p o)
    (found : Machine.findProc p name = .ok q) :
    Fit o (locals p q a) (entrySlots q s) := by
  apply Copies.enter Shape.capture? (literal p) (blank := .empty) h valid rfl
    (pool q (List.mem_of_find?_eq_some (procedure found)))
  intro c v dst held copy
  cases c <;> cases copy
  case span => obtain ⟨_,rfl⟩ := held; exact ⟨_,rfl⟩
  case bytes => obtain ⟨_,rfl,within⟩ := held; exact ⟨_,rfl,within⟩

def Fits (i : Nat) : Shape → Cell → Prop
  | .empty, .empty => True
  | .value d, .value t => d = t
  | .value (.product [d]), .boxed j item => i = j ∧ (item = none ∨ item = some d)
  | .boxed, .boxed j none | .value _, .owned j | .opaque, .owned j => i = j
  | .bytes _ _ n, .bytes j _ m => i = j ∧ n = m
  | .span, .words j .span | .owner, .words j .owner => i = j
  | .reference d, .reference j fs | .slice d, .slice j fs => i = j ∧ ∀ f ∈ fs, d.field f.1 = some f.2
  | _, _ => False

instance (i : Nat) (shape cell) : Decidable (Fits i shape cell) := by
  unfold Fits; split <;> infer_instance

private theorem Fits.capture {shape : Shape} {cell : Cell} (h : Fits i shape cell)
    (ok : shape.holds o s[i]!) : cell.holds s s[i]! := by
  unfold Fits at h
  split at h
  · exact ok
  · cases h; exact ok
  · obtain ⟨rfl,shape⟩ := h
    obtain ⟨v,hv,terms⟩ := ok
    obtain ⟨_,rfl,fields⟩ := (Data.accepts_parts (d := .product [_]) rfl).mp terms
    obtain ⟨_,rfl⟩ := List.length_eq_one_iff.mp fields.1
    refine ⟨_,hv,rfl,?_⟩
    rcases shape with eq | eq <;> simp [eq]
    exact (Members.cons.mp fields).1
  · cases h; obtain ⟨v,hv⟩ := ok; exact ⟨v,hv,rfl,by simp⟩
  · cases h; obtain ⟨v,hv,_⟩ := ok; exact ⟨rfl,by rw [hv]; rfl⟩
  · cases h; exact ⟨rfl,ok.1⟩
  · obtain ⟨rfl,_⟩ := h; obtain ⟨v,hv,_⟩ := ok; exact ⟨v,hv,rfl⟩
  · cases h; exact ⟨rfl,ok⟩
  · cases h; exact ⟨rfl,ok⟩
  · obtain ⟨rfl,paths⟩ := h
    obtain ⟨v,hv,valid⟩ := Referent.target ok
    exact ⟨_,hv,rfl,Referent.covers valid paths⟩
  · obtain ⟨rfl,paths⟩ := h
    obtain ⟨xs,lo,hi,hv,valid⟩ := ok
    exact ⟨xs,lo,hi,hv,rfl,fun i v seen => Referent.covers (valid i v seen) paths⟩
  · contradiction

private theorem Fits.width (good : Fits i shape cell) : cell.width = shape.width := by
  unfold Fits at good
  split at good <;> first | rfl | exact good.2.symm | contradiction

def Receives (p : Checked) (f : CheckedProc) (picked : Shapes) : Prop :=
  let formal := inputs p f
  formal.size = picked.size ∧ ∀ j : Fin picked.size, Fits j.val picked[j.val]! formal[j.val]!

instance (p f picked) : Decidable (Receives p f picked) := by unfold Receives; infer_instance

theorem Fit.receives (actual : Fit o a s) (ok : Receives p f a) : Realizes s (inputs p f) s :=
  SlotRelation.ofWidth ok.1 actual.size.symm rfl fun i h => Fits.capture (ok.2 ⟨i,h⟩) (actual.slot i)

theorem Receives.widths (ok : Receives p f a) : Interleaving.widths (inputs p f) = strides a :=
  funext (SlotRelation.ofWidth (rel := fun c s => c.width = s.width)
    ok.1 (s := a) rfl rfl fun i h => (ok.2 ⟨i,h⟩).width).slot

def Shape.separate : Shape → Shape → Prop
  | .bytes left _ _, .bytes right _ _ => ∃ x ∈ left, ∃ y ∈ right, x.frame = y.frame ∧ (x.slot ≠ y.slot ∨ x.coordinate.separate y.coordinate)
  | _, _ => True

instance (x y) : Decidable (Shape.separate x y) := by unfold Shape.separate; split <;> infer_instance

/-- A writer needs permission at every enclosing range. Two captures
    may use separate inputs or disjoint fields of one input. -/
def Permitted (target : Proc) (row : Shapes) (xs peers : List Nat) : Prop :=
  ∀ arg : Fin xs.length, let i := xs[arg]
    Hosted.editable target arg → row[i]!.origin?.isSome = true →
      row[i]!.writable = true ∧ ∀ j ∈ peers, i ≠ j → row[i]!.separate row[j]!

/-- Only an editable view needs a search through the other captures. -/
instance (d row xs peers) : Decidable (Permitted d row xs peers) := by
  unfold Permitted
  simp only [Decidable.imp_iff_not_or (a := _ = true)]
  infer_instance

def Captures (c : Arm p arm) (row : Shapes) (peers : List Nat) : Prop :=
  Receives p c.proc (gatherArgs row arm.slots) ∧ Permitted c.proc.decl row arm.slots peers

instance (c : Arm p arm) (row xs) : Decidable (Captures c row xs) := by
  unfold Captures Receives
  rw [← c.checked.formal.property]
  infer_instance

abbrev Dispatch (c : Interleaving.Certificate p q pc) (row : Shapes) :=
  let xs := c.site.left.slots ++ c.site.right.slots
  row.size = q.decl.slots.length ∧ Captures c.left row xs ∧ Captures c.right row xs

theorem Captures.widths {c : Arm p arm} (ok : Captures c a xs) : Widths.passed (strides a) arm.slots c.widths := by
  intro i hi
  rw [Arm.widths,Receives.widths ok.1]
  simp only [strides,gatherArgs_value a arm.slots (List.getElem?_eq_getElem hi)]

theorem Shape.byte {shape : Shape} (used : shape.holds o (some (.byteView v))) :
    ∃ roots w n, shape = .bytes roots w n ∧ Bounded o roots w n v := by
  cases shape with
  | empty => contradiction
  | value d =>
    obtain ⟨x,eq,value⟩ := used
    cases eq
    cases Data.shape value
  | reference => contradiction
  | slice => obtain ⟨_,_,_,eq,_⟩ := used; cases eq
  | bytes =>
    obtain ⟨_,eq,within⟩ := used
    cases eq
    exact ⟨_,_,_,rfl,within⟩
  | span => obtain ⟨_,eq⟩ := used; cases eq
  | owner => obtain ⟨_,_,eq⟩ := used; cases eq
  | «opaque» => exact (used.2 v rfl).elim
  | boxed => obtain ⟨_,eq⟩ := used; cases eq

theorem Fit.origin {i : Nat} (h : Fit o a s) (byte : s[i]! = some (.byteView v)) :
    ∃ roots w n, a[i]! = .bytes roots w n ∧ Bounded o roots w n v :=
  Shape.byte (byte ▸ h.slot i)

theorem Fit.view (h : Fit o a s) (view : a[i]!.origin?.isSome) :
    ∃ v, liveAt s i = .ok (.byteView v) ∧ readByteView s i = .ok v ∧
      ∀ child, ByteOrigin.Within v child → a[i]!.narrow.holds o (some (.byteView child)) := by
  have cell := h.slot i
  cases eq : a[i]! <;> simp [eq,Shape.origin?] at view
  rw [eq] at cell
  obtain ⟨v,hv,bounds⟩ := cell
  have held := liveAt_iff.mpr hv
  exact ⟨v,held,by simp [readByteView,held],
    fun child part => ⟨child,rfl,bounds.narrow (extent_within _ part)⟩⟩

theorem Fit.backed (h : Fit o a s) (safe : Frames.valid o m) : Backed (strides a) s m := by
  intro i v byte
  obtain ⟨roots,_,_,shape,known⟩ := h.origin byte
  simp only [strides,shape,Shape.width]
  obtain ⟨pos,member⟩ := List.exists_mem_of_ne_nil roots known.1
  obtain ⟨f,_,frame,held,within,_⟩ := known.2 pos member
  exact within.backed ((safe f (List.mem_of_getElem? frame)).1 _ _ held)

theorem Fit.exclusive (h : Fit o a s) (safe : Frames.valid o m)
    (allowed : Permitted d a xs peers) : ExclusiveOn (strides a) d s xs peers := by
  intro i j hj x y neq mutable vx vy region offset lhit rhit
  obtain ⟨_,edit,n,ref,l⟩ := h.origin vx
  obtain ⟨_,_,_,other,r⟩ := h.origin vy
  simp only [strides,other,Shape.width] at rhit
  obtain ⟨right,alone⟩ := allowed i mutable (by rw [ref]; rfl)
  have editable : edit = true := by cases edit <;> simp_all [Shape.writable]
  have apart := alone j hj neq
  rw [ref,other] at apart
  obtain ⟨u,hu,v,hv,same,distinct⟩ := apart
  obtain ⟨f,_,frame,left,within,grant,lpos⟩ := l.2 u hu
  obtain ⟨_,_,frame',right',extent',_,rpos⟩ := r.2 v hv
  rw [←same,frame] at frame'
  cases frame'
  have mutable := grant editable
  simp only [strides,ref,Shape.width] at lhit
  by_cases sameSlot : u.slot = v.slot
  · rw [←sameSlot,left] at right'
    cases right'
    exact Coordinate.apart (distinct.resolve_left (fun neq => neq sameSlot)) lpos rpos lhit rhit
  exact (safe f (List.mem_of_getElem? frame)).2 _ _ _ _ sameSlot mutable left right' _ _
    (lhit.inside within) (rhit.inside extent')

theorem Fit.inputs {c : Certificate p q pc} (h : Fit o a s) (safe : Frames.valid o m)
    (ready : Dispatch c a) : Inputs c s m := by
  obtain ⟨_,left,right⟩ := ready
  exact Inputs.ofCaller (h.backed safe) left.widths right.widths
    (h.exclusive safe left.2) (h.exclusive safe right.2)
    (Fit.receives (h.gather _) left.1) (Fit.receives (h.gather _) right.1)

/-- Unknown payloads can cross a fork intact. They cannot authorize
    a projection, a byte access or a release. -/
def signature (p : Checked) (d : Proc) : Shapes :=
  let paths := Thunk.mk fun _ => projections p.procs
  let target (t : Ty) := match Data.ofType p.records t with
    | some d => Referent.plain d
    | none => .fields (selectedFields p.records paths t)
  d.args.toArray.mapIdx fun i slot =>
    let view (edit : Bool) (n : Nat) := Shape.bytes [⟨0,p.byteData.size+i,.start⟩] edit n
    if !slot.live then Shape.empty else
    match slot.ty with
    | .ref t => .reference (target t)
    | .slice t => .slice (target t)
    | .bytes | .mutbytes | .packedBytes .. => view slot.ty.isExclusiveView 1
    | .view w t => view w (objectWidth p.records t)
    | .span => .span
    | .owner => .owner
    | t => match Data.ofType p.records t with
      | some data => .value data
      | none => if (singleField? p.records t).isSome then .boxed else .opaque

def Origin.entry (p : Checked) (d : Proc) (s : Slots) : Origin :=
  let pool : Slots := p.byteData.mapIdx fun i bs =>
    if anyLiteral p (·.region == i) then some (.byteView ⟨i,0,bs.size⟩) else none
  ⟨fun i => p.byteData.size ≤ i && Hosted.editable d (i-p.byteData.size), pool ++ s,
    fun i => if i < p.byteData.size then 1 else Hosted.width p.records d (i-p.byteData.size)⟩

theorem Pool.entry : Pool p [Origin.entry p d s] := by
  intro q here slot local_ lit shape ref hit
  have used : anyLiteral p (·.region == lit.region) :=
    List.any_eq_true.mpr ⟨q,here,List.any_eq_true.mpr ⟨slot,local_,by simp [ref]⟩⟩
  unfold literal at hit
  split at hit <;> cases hit
  obtain ⟨data,seen,len⟩ := Option.map_eq_some.mp ‹_›
  obtain ⟨inside,equal⟩ := Array.getElem?_eq_some_iff.mp seen
  let v : ByteView := ⟨lit.region,0,lit.data.size⟩
  let base := Origin.entry p d s
  have held : base.slots[lit.region]! = some (.byteView v) := by
    simp [base,Origin.entry,v,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.getElem?_append,
      inside,equal,len,used]
  refine ⟨v,rfl,by simp,fun pos member => ?_⟩
  cases List.mem_singleton.mp member
  refine ⟨base,v,rfl,held,?_,by simp,rfl⟩
  have width : base.sizes lit.region = 1 := by simp [base,Origin.entry,inside]
  rw [width]
  exact .refl _

def Arguments (p : Checked) (d : Proc) (s : Slots) (m : Memory) : Prop :=
  Fit [Origin.entry p d s] (signature p d) s ∧ (Origin.entry p d s).valid m

def Shape.slots : DataSlots Shape where
  empty := .empty
  value := .value
  ref := fun d => .reference (.plain d)
  data? | .value d => some d | _ => none
  select | .reference d, path => d.field path | _, _ => none
  discard c := c matches .value .. | .bytes ..
  whole? c := match c with
    | .span | .owner | .bytes .. | .slice .. => some c
    | _ => none
  span := .span
  subslice | .reference d => .slice d | _ => .empty
  item | .slice d => .reference d | _ => .empty
  sequence? | .span | .owner => some .words | .bytes _ _ n => some (.bytes n) | .slice .. => some .slice | _ => none
  field c op n := match c with
    | .bytes roots edit _ => .bytes (roots.advance (Coordinate.ofOp op)) edit n
    | _ => .empty
  present s := s != .empty

theorem Shape.models (o : Frames) : Shape.slots.Models (Shape.holds o) where
  vacant := rfl
  read := by
    intro c v d seen data
    cases c <;> cases data
    exact seen
  write := fun valid => ⟨_,rfl,valid⟩
  borrow := fun valid => valid
  discard := by
    intro c v m held ok
    cases c <;> try contradiction
    case value => obtain ⟨x,live,data⟩ := held; exact ⟨x,live,Data.release data⟩
    case bytes => obtain ⟨_,live,_⟩ := held; exact ⟨_,live,by simp [Reference.release]⟩
  whole := by
    intro c v d held kind
    cases c <;> cases kind <;> exact ⟨rfl,held⟩
  array := fun _ _ _ _ items => ⟨_,_,_,rfl,items⟩
  span := fun xs => ⟨xs,rfl⟩
  sequence := by
    intro c v t seen kind
    cases c <;> cases kind
    case span => exact .inl seen
    case owner => exact .inr seen
    case bytes => obtain ⟨_,held,_⟩ := seen; exact ⟨_,held⟩
    case slice =>
      obtain ⟨xs,lo,hi,loc,each⟩ := seen
      exact ⟨xs,lo,hi,loc,each,fun _ _ _ items => ⟨_,_,_,rfl,items⟩⟩
  field := by
    intro c parent child width n op live kind inside place
    cases c <;> cases kind
    obtain ⟨_,eq,bounded⟩ := live
    cases Value.byteView.inj (Option.some.inj eq)
    exact ⟨child,rfl,bounded.advance inside place⟩
  target := by
    intro c v path t seen hit
    cases c <;> try contradiction
    obtain ⟨_,held,ok⟩ := Referent.target seen
    exact ⟨_,held,Referent.project ok hit⟩
  occupied := by
    intro c v seen
    cases c <;> simp [Shape.holds,Referent.sliced,Referent.borrowed] at seen <;> simp [Shape.slots]
    all_goals cases v <;> simp_all

def word (a : Shapes) (x : Arg) := decide (Shape.slots.word a x)

theorem Fit.word (h : Fit o a s) (valid : word a x) : ∃ v, readArg s x = .ok v :=
  ((Shape.models o).scalars h).word (of_decide_eq_true valid)

end Vive.Core.Reference.Interleaving.Entry
