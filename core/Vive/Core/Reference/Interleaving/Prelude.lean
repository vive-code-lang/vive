-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Span
import Vive.Core.Reference.Interleaving.Transfers
import Vive.Core.Reference.Interleaving.Objects

/-! Derive the dispatch preconditions from the caller's actual setup. -/
namespace Vive.Core.Reference.Interleaving.Entry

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
  | reference (d : Data)
  | slice (d : Data)
  | bytes (origin : Bounds) (write : Bool) (width : Nat)
  | span | owner
  deriving Inhabited, DecidableEq

structure Origin where
  decl : Proc
  slots : Slots
  sizes : Widths

def Origin.valid (o : Origin) (m : Memory) : Prop :=
  Backed o.sizes o.slots m ∧ Exclusive o.sizes o.decl o.slots

abbrev Frames := List Origin

def Frames.valid (o : Frames) (m : Memory) := ∀ f ∈ o, f.valid m

theorem Origin.valid.first (h : Origin.valid o m) : Frames.valid [o] m :=
  fun _ present => (List.mem_singleton.mp present).symm ▸ h

def Bounded (o : Frames) (origins : Bounds) (write : Bool) (width : Nat) (v : ByteView) :=
  origins ≠ [] ∧ ∀ pos ∈ origins, ∃ f parent, o[pos.frame]? = some f ∧
    f.slots[pos.slot]! = some (.byteView parent) ∧ ByteOrigin.Within (extent (f.sizes pos.slot) parent) (extent width v) ∧
    (write = true → editableAt f.decl pos.slot) ∧ pos.coordinate.valid parent.start (extent width v)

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
  | .reference d, v => ∃ x, v = some (.reference x) ∧ d.accepts x
  | .slice d, v => ∃ xs lo hi, v = some (.slice xs lo hi) ∧
      ∀ (i : Nat) x, (xs.toSubarray lo hi)[i]? = some x → d.accepts x
  | .bytes i w n, v => ∃ x, v = some (.byteView x) ∧ Bounded o i w n x
  | .span, v => ∃ xs, v = some (.span xs)
  | .owner, v => ∃ id xs, v = some (.owner id xs)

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

private theorem Fit.put (h : Fit o a s) (i : Nat) (ok : shape.holds o value) :
    Fit o (a.set! i shape) (s.set! i value) :=
  SlotRelation.put h i ok

private def localShape (a : Shapes) (slot : Slot) :=
  match slot.byteSource with
  | some (.input i) => a[i]!
  | _ => Shape.empty

def initialized (q : CheckedProc) (a : Shapes) := q.decl.locals.all fun slot =>
  match slot.byteSource with
  | some (.input i) => a[i]!.origin?.isSome || a[i]! == .span
  | none => true
  | some (.literal _) => false

def locals (q : CheckedProc) (a : Shapes) := a ++ q.decl.locals.toArray.map (localShape a)

theorem Fit.enter (h : Fit o a s) (valid : initialized q a) :
    Fit o (locals q a) (entrySlots q s) := by
  apply SlotRelation.enter h q (localShape a)
  intro value declared
  have legal := List.all_eq_true.mp valid value declared
  unfold localShape initialLocal
  cases chosen : value.byteSource with
  | none => rfl
  | some source =>
    cases source with
    | literal _ => simp_all
    | input j =>
      have shape := h.slot j
      have value : initialView s (.input j) = s[j]! := by
        cases ty : a[j]! <;> simp [chosen,ty,Shape.origin?] at legal
        all_goals
          rw [ty] at shape
          first | obtain ⟨v,stored,_⟩ := shape | obtain ⟨v,stored⟩ := shape
          rw [initialView,← CallInventory.value_eq_join,stored]; rfl
      simpa [value] using shape

theorem Fit.gather (h : Fit o a s) (xs : List Nat) :
    Fit o (gatherArgs a xs) (gatherArgs s xs) :=
  SlotRelation.gather h xs

def Fits (i : Nat) : Shape → Cell → Prop
  | .empty, .empty => True
  | .value (.scalar k), .scalar t => k = t
  | .value (.product ks), .product ts => ks = ts
  | .value (.product [_]), .boxed j => i = j
  | .value _, .owned j => i = j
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
  · cases h
    obtain ⟨v,hv,terms⟩ := ok
    cases v <;> try contradiction
    exact ⟨_,hv,terms⟩
  · cases h
    obtain ⟨v,hv,terms⟩ := ok
    cases v <;> try contradiction
    cases terms with
    | cons _ rest => cases rest; exact ⟨_,hv,rfl⟩
  · cases h; obtain ⟨v,hv,_⟩ := ok; exact ⟨rfl,by rw [hv]; rfl⟩
  · obtain ⟨rfl,_⟩ := h; obtain ⟨v,hv,_⟩ := ok; exact ⟨v,hv,rfl⟩
  · cases h; exact ⟨rfl,ok⟩
  · cases h; exact ⟨rfl,ok⟩
  · obtain ⟨rfl,paths⟩ := h
    obtain ⟨v,hv,valid⟩ := ok
    exact ⟨_,hv,rfl,Data.fields valid paths⟩
  · obtain ⟨rfl,paths⟩ := h
    obtain ⟨xs,lo,hi,hv,valid⟩ := ok
    exact ⟨xs,lo,hi,hv,rfl,fun i v seen => Data.fields (valid i v seen) paths⟩
  · contradiction

private theorem Fits.width (good : Fits i shape cell) : cell.width = shape.width := by
  unfold Fits at good
  split at good <;> first | rfl | exact good.2.symm | contradiction

def Receives (p : Checked) (f : CheckedProc) (picked : Shapes) : Prop :=
  let formal := inputs p f
  formal.size = picked.size ∧ ∀ j : Fin picked.size, Fits j.val picked[j.val]! formal[j.val]!

instance (p f picked) : Decidable (Receives p f picked) := by unfold Receives; infer_instance

theorem Fit.receives (actual : Fit o a s) (ok : Receives p f a) : Realizes s (inputs p f) s := by
  refine ⟨ok.1.trans actual.size, fun i => ?_⟩
  by_cases inside : i < a.size
  · exact Fits.capture (ok.2 ⟨i,inside⟩) (actual.slot i)
  · rw [getElem!_neg (inputs p f) i (ok.1.symm ▸ inside),getElem!_neg s i (actual.size ▸ inside)]
    rfl

theorem Receives.widths (ok : Receives p f a) : Interleaving.widths (inputs p f) = strides a := by
  funext i
  by_cases inside : i < a.size
  · exact (ok.2 ⟨i,inside⟩).width
  · simp only [Interleaving.widths,strides,getElem!_neg a i inside,getElem!_neg (inputs p f) i (ok.1.symm ▸ inside)]
    rfl

def Captures (c : Arm p arm) (a : Shapes) : Prop := Receives p c.proc (gatherArgs a arm.slots)

instance (c : Arm p arm) (a : Shapes) : Decidable (Captures c a) := by unfold Captures; infer_instance

theorem Fit.captures {c : Arm p arm} (h : Fit o a s) (ok : Captures c a) :
    Realizes (Interleaving.gather s arm) (inputs p c.proc) (Interleaving.gather s arm) :=
  (h.gather _).receives ok

theorem Captures.widths {c : Arm p arm} (ok : Captures c a) : Widths.passed (strides a) arm.slots c.widths := by
  intro i hi
  rw [Arm.widths,Receives.widths ok]
  simp only [strides,gatherArgs_value a arm.slots (List.getElem?_eq_getElem hi)]

def Shape.separate : Shape → Shape → Prop
  | .bytes left _ _, .bytes right _ _ => ∃ x ∈ left, ∃ y ∈ right, x.frame = y.frame ∧ (x.slot ≠ y.slot ∨ x.coordinate.separate y.coordinate)
  | _, _ => True

instance (x y) : Decidable (Shape.separate x y) := by unfold Shape.separate; split <;> infer_instance

/-- A writer needs permission at every enclosing range. Two captures
    may use separate inputs or disjoint fields of one input. -/
def Permitted (q : Proc) (row : Shapes) (xs : List Nat) : Prop :=
  ∀ i ∈ xs, editableAt q i → row[i]!.origin?.isSome = true →
    row[i]!.writable = true ∧ ∀ j ∈ xs, i ≠ j → row[i]!.separate row[j]!

instance (q row xs) : Decidable (Permitted q row xs) := by unfold Permitted; infer_instance

theorem Shape.byte {shape : Shape} (used : shape.holds o (some (.byteView v))) :
    ∃ roots w n, shape = .bytes roots w n ∧ Bounded o roots w n v := by
  cases shape with
  | empty => contradiction
  | value d =>
    obtain ⟨x,eq,value⟩ := used
    cases eq
    cases d <;> try contradiction
    cases ‹Scalar› <;> contradiction
  | reference => obtain ⟨_,eq,_⟩ := used; cases eq
  | slice => obtain ⟨_,_,_,eq,_⟩ := used; cases eq
  | bytes =>
    obtain ⟨_,eq,within⟩ := used
    cases eq
    exact ⟨_,_,_,rfl,within⟩
  | span => obtain ⟨_,eq⟩ := used; cases eq
  | owner => obtain ⟨_,_,eq⟩ := used; cases eq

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
  exact ⟨v,held,by simp [readByteView,held,bind,Except.bind,pure,Except.pure],
    fun child part => ⟨child,rfl,bounds.narrow (extent_within _ part)⟩⟩

theorem Fit.valid (h : Fit o a s) (safe : Frames.valid o m) (allowed : Permitted d a xs) :
    Backed (strides a) s m ∧ ExclusiveOn (strides a) d s xs := by
  constructor
  · intro i v byte
    obtain ⟨roots,_,_,shape,known⟩ := h.origin byte
    simp only [strides,shape,Shape.width]
    obtain ⟨pos,member⟩ := List.exists_mem_of_ne_nil roots known.1
    obtain ⟨f,_,frame,held,within,_⟩ := known.2 pos member
    exact within.backed ((safe f (List.mem_of_getElem? frame)).1 _ _ held)
  · intro i hi j hj x y neq mutable vx vy region offset lhit rhit
    obtain ⟨_,edit,n,ref,l⟩ := h.origin vx
    obtain ⟨_,_,_,other,r⟩ := h.origin vy
    simp only [strides,other,Shape.width] at rhit
    obtain ⟨right,alone⟩ := allowed i hi mutable (by simp [ref,Shape.origin?])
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
    (allowed : Permitted q.decl a (c.site.left.slots ++ c.site.right.slots))
    (left : Captures c.left a) (right : Captures c.right a) : Inputs c s m := by
  obtain ⟨fit,apart⟩ := h.valid safe allowed
  exact Inputs.ofCaller fit left.widths right.widths apart (h.captures left) (h.captures right)

private def layout (p : Checked) : Ty → Option Data
  | .named n params => do
    let r ← p.records.find? (·.name == n)
    return .product (← scalarFields? r params)
  | t => (Scalar.ofType t).map .scalar

def signature (p : Checked) (d : Proc) : Option Shapes := do
  let shapes ← d.args.zipIdx.mapM fun (slot,i) =>
    if !slot.live then some Shape.empty else
    match slot.ty with
    | .ref t => (layout p t).map .reference
    | .slice t => (layout p t).map .slice
    | .bytes => some (.bytes [⟨0,i,.start⟩] false 1)
    | .mutbytes => some (.bytes [⟨0,i,.start⟩] true 1)
    | .packedBytes w _ => some (.bytes [⟨0,i,.start⟩] w 1)
    | .view w t => some (.bytes [⟨0,i,.start⟩] w (objectWidth p.records t))
    | .span => some .span
    | .owner => some .owner
    | t => (layout p t).map .value
  return shapes.toArray

def Origin.entry (p : Checked) (d : Proc) (s : Slots) : Origin := ⟨d,s,Hosted.width p.records d⟩

def Arguments (p : Checked) (d : Proc) (s : Slots) (m : Memory) : Prop :=
  ∃ a, signature p d = some a ∧ Fit [Origin.entry p d s] a s ∧ (Origin.entry p d s).valid m

def Shape.slots : DataSlots Shape where
  empty := .empty
  value := .value
  ref := .reference
  data? | .value d => some d | _ => none
  present s := s != .empty

theorem Shape.models (o : Frames) : Shape.slots.Models (Shape.holds o) where
  vacant := rfl
  read := by
    intro c v d seen data
    cases c <;> cases data
    exact seen
  write := fun valid => ⟨_,rfl,valid⟩
  borrow := fun valid => ⟨_,rfl,valid⟩
  occupied := by
    intro c v seen
    cases c <;> simp [Shape.holds] at seen <;> simp [Shape.slots]
    all_goals cases v <;> simp_all

def word (a : Shapes) (x : Arg) := decide (Shape.slots.word a x)

theorem Fit.word (h : Fit o a s) (valid : word a x) : ∃ v, readArg s x = .ok v :=
  ((Shape.models o).scalars h).word (of_decide_eq_true valid)

def Shape.words (v : Shape) := v matches .span | .owner
def Shape.hasLength (v : Shape) := v.words || (v matches .bytes .. | .slice ..)

private theorem Fit.words (h : Fit o a s) (valid : a[i]!.words) :
    ∃ xs n, readWords s i = .ok xs ∧ readLength s i = .ok n := by
  have cell := h.slot i
  cases eq : a[i]! <;> simp [eq,Shape.words] at valid <;> rw [eq] at cell
  · exact readWords_length (.inl cell)
  · exact readWords_length (.inr cell)

private theorem Fit.length (h : Fit o a s) (valid : a[i]!.hasLength) :
    ∃ n, readLength s i = .ok n := by
  rcases Bool.or_eq_true_iff.mp valid with words | other
  · obtain ⟨_,_,_,ok⟩ := h.words words
    exact ⟨_,ok⟩
  have cell := h.slot i
  cases eq : a[i]! <;> simp [eq] at other <;> rw [eq] at cell
  · obtain ⟨_,lo,hi,hv,_⟩ := cell
    exact ⟨hi-lo,by simp [readLength,liveAt_iff.mpr hv,bind,Except.bind,pure,Except.pure]⟩
  · obtain ⟨v,hv,_⟩ := cell
    exact ⟨v.length,by simp [readLength,liveAt_iff.mpr hv,bind,Except.bind,pure,Except.pure]⟩

/-- An instruction before dispatch. Refusal preserves the incoming slots. -/
inductive Setup (a : Shapes) : Op → Shapes → Bool → Prop where
  | data (h : Shape.slots.Rule a op e) : Setup a op e.1 e.2
  | length (kind : a[i]!.hasLength) : Setup a (.len d i) (a.set! d (.value (.scalar .word))) false
  | span (kind : a[i]!.words) (start : word a x) (count : word a y) :
      Setup a (.openSpan d i x y) (a.set! d .span) true
  | slice (kind : a[i]! = .slice t) (start : word a x) (count : word a y) :
      Setup a (.openSlice d i x y) (a.set! d (.slice t)) true
  | window (kind : a[i]!.origin?.isSome) (start : word a x) (count : word a y) :
      Setup a (.openWindow ⟨d,i,x,y,none⟩) (a.set! d a[i]!.narrow) true
  | whole (kind : a[i]!.hasLength) : Setup a (.object (.reborrow d i)) (a.set! d a[i]!) false
  | objects (proj : Projection (fun x => word a x) op d i parent child) (kind : a[i]! = .bytes roots edit width)
      (src : max 1 width = parent) (dst : 1 ≤ child) :
      Setup a op (a.set! d (.bytes (roots.advance (Coordinate.ofOp op)) edit child)) true
  | release (kind : a[i]!.origin?.isSome) : Setup a (.drop i) (a.set! i .empty) false

private def project? (proj : Projection (fun x => word a x) op d i parent child) :
    Option {next : Shapes × Bool // Setup a op next.1 next.2} :=
  match kind : a[i]! with
  | .bytes roots edit width =>
    if fits : max 1 width = parent ∧ 1 ≤ child then
      some ⟨(a.set! d (.bytes (roots.advance (Coordinate.ofOp op)) edit child),true),.objects proj kind fits.1 fits.2⟩ else none
  | _ => none

def setup? (a : Shapes) : (op : Op) → Option {next : Shapes × Bool // Setup a op next.1 next.2}
  | .len d i => if h : a[i]!.hasLength then some ⟨(a.set! d (.value (.scalar .word)),false),.length h⟩ else none
  | .openSpan d i x y => if h : a[i]!.words ∧ word a x ∧ word a y then
      some ⟨(a.set! d .span,true),.span h.1 h.2.1 h.2.2⟩ else none
  | .openSlice d i x y =>
    match kind : a[i]! with
    | .slice t => if h : word a x ∧ word a y then
        some ⟨(a.set! d (.slice t),true),.slice kind h.1 h.2⟩ else none
    | _ => none
  | .openWindow ⟨d,i,x,y,none⟩ => if h : a[i]!.origin?.isSome ∧ word a x ∧ word a y then
      some ⟨(a.set! d a[i]!.narrow,true),.window h.1 h.2.1 h.2.2⟩ else none
  | .object (.reborrow d i) =>
    if h : a[i]!.hasLength then some ⟨(a.set! d a[i]!,false),.whole h⟩ else none
  | .object (.view _ _ x y _) =>
    if ok : word a x ∧ word a y then project? (.window ok.1 ok.2) else none
  | .object (.project _ _ index field) =>
    if ok : word a index ∧ field.offset + field.count * field.layout.size ≤ field.parent.layout.size then
      project? (.field ok.1 ok.2) else none
  | .drop i => if h : a[i]!.origin?.isSome then some ⟨(a.set! i .empty,false),.release h⟩
      else (Shape.slots.rule? a (.drop i)).map fun r => ⟨r.val,.data r.property⟩
  | op => (Shape.slots.rule? a op).map fun r => ⟨r.val,.data r.property⟩

theorem Setup.sound (step : Setup row op next refuses) (h : Fit o row s) :
    (∃ out, runOp policy s m op = .ok ⟨true,out,m⟩ ∧ Fit o next out) ∨
    (refuses = true ∧ runOp policy s m op = .ok ⟨false,s,m⟩) := by
  cases step with
  | data rule => exact rule.sound (Shape.models o) h
  | release kind =>
    obtain ⟨v,held,_,_⟩ := h.view kind
    exact .inl ⟨_,by simp [runOp,held,Reference.release,bind,Except.bind,pure,Except.pure] <;> rfl,h.put _ rfl⟩
  | window kind start count =>
    obtain ⟨v,_,seen,narrow⟩ := h.view kind
    obtain ⟨i,hi⟩ := h.word start
    obtain ⟨n,hn⟩ := h.word count
    cases cut : v.window i.toNat n.toNat
    · exact .inr ⟨rfl,by simp [runOp,readWindowStart,seen,hi,hn,cut,bind,Except.bind,pure,Except.pure]⟩
    · exact .inl ⟨_,by simp [runOp,readWindowStart,seen,hi,hn,cut,bind,Except.bind,pure,Except.pure] <;> rfl,
        h.put _ (narrow _ (ByteView.window_within cut))⟩
  | @whole i d kind =>
    obtain ⟨_,len⟩ := h.length kind
    obtain ⟨v,live,_⟩ := Result.bind_ok len
    exact .inl ⟨_,by simp [runOp,objectOp,live,bind,Except.bind,pure,Except.pure] <;> rfl,
      h.put d (liveAt_iff.mp live ▸ h.slot i)⟩
  | @objects op d i parent child roots edit width proj kind src dst =>
    have cell := h.slot i
    rw [kind] at cell
    obtain ⟨v,hv,bounds⟩ := cell
    rcases proj.run (policy := policy) (m := m) h.word src dst (readByteView_iff.mpr hv) with refusal | ⟨v',done,part,position⟩
    · exact .inr ⟨rfl,refusal⟩
    exact .inl ⟨_,done,h.put _ ⟨v',rfl,bounds.advance part position⟩⟩
  | length kind =>
    obtain ⟨n,seen⟩ := h.length kind
    exact .inl ⟨_,by simp [runOp,seen,bind,Except.bind,pure,Except.pure] <;> rfl,
      h.put _ ⟨.word n.toUInt64,rfl,True.intro⟩⟩
  | @slice j _ _ _ _ kind start count =>
    have source := h.slot j
    rw [kind] at source
    obtain ⟨xs,lo,hi,hv,valid⟩ := source
    obtain ⟨i,first⟩ := h.word start
    obtain ⟨n,size⟩ := h.word count
    cases cut : Span.project (xs.toSubarray lo hi) i.toNat n.toNat
    · exact .inr ⟨rfl,by simp [runOp,liveAt_iff.mpr hv,first,size,cut,bind,Except.bind,pure,Except.pure]⟩
    · refine .inl ⟨_,by simp [runOp,liveAt_iff.mpr hv,first,size,cut,bind,Except.bind,pure,Except.pure] <;> rfl,
        h.put _ ⟨_,_,_,rfl,?_⟩⟩
      intro pos v seen
      rw [Span.restore_endpoints,Span.read_project cut] at seen
      split at seen <;> first | exact valid _ _ seen | contradiction
  | span kind start count =>
    obtain ⟨xs,_,seen,_⟩ := h.words kind
    obtain ⟨i,hi⟩ := h.word start
    obtain ⟨n,hn⟩ := h.word count
    cases cut : Span.project xs i.toNat n.toNat
    · exact .inr ⟨rfl,by simp [runOp,seen,hi,hn,cut,bind,Except.bind,pure,Except.pure]⟩
    · exact .inl ⟨_,by simp [runOp,seen,hi,hn,cut,bind,Except.bind,pure,Except.pure] <;> rfl,h.put _ ⟨_,rfl⟩⟩

end Vive.Core.Reference.Interleaving.Entry
