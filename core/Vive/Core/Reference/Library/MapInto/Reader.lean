-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.MapInto.Transfer
import Vive.Core.Reference.Library.Adapter.Structure
import Vive.Core.Reference.Library.Adapter.Objects

/-! Follow the selected graph through an exhausted cursor, a resident
    at the current index, or a gap before the next resident. -/
namespace Vive.Core.Reference.Library.MapInto
open Adapter

inductive Mark where | pos | stop | index | seek | hash | len | width | quarter | capacity | mask | reset deriving DecidableEq
inductive Data where | row | after | key | value deriving DecidableEq
abbrev Part := Payload Mark Data
abbrev Frame := Structured Mark Data
abbrev Slot := Symbol Mark Part
private def num (m : Mark) : Part := .word (.ref m)
private def reg (m : Mark) : Slot := .word (.ref m)
private def obj (d : Data) : Slot := .object (.atom d)
private def bank (d : Data) (v : Part) : Part := .tuple [.atom d,v]
private def owner := bank .row (num .mask)
private def current := bank .row (num .pos)
private def advanced := bank .after (num .stop)
private def wrap (v : Part) : Part := .tuple [v]
private def frame (v : Part) : Frame := #[.object v,.vacant,.vacant]
-- Exhaustion gives none. A true flag places the hit at the current index.
private def classify (x : Cursor) := x.hit.map (fun _ => x.start.toNat == x.pos)
private abbrev Input (b) := Sample classify b

private def env (b) (x : Input b) : Env Mark Data where
  scalar
    | .pos => x.val.start | .stop => x.val.after.start | .len => x.val.t.len.toUInt64
    | .index => x.val.pos.toUInt64 | .seek => (x.val.start.toNat+1).toUInt64 | .hash => x.val.pair.hash
    | .quarter => x.val.t.width.toUInt64 >>> 2 | .capacity => (WordMap.room x.val.t.width).toUInt64
    | .width => x.val.t.width.toUInt64 | .mask => x.val.t.mask | .reset => x.val.t.width.toUInt64-1
  object
    | .row => x.val.t.row | .after => x.val.after.t.row
    | .key => x.val.pair.key | .value => x.val.pair.value
  policy := x.val.policy
  units := 0
  memory
    | 1 => x.val.release
    | 2 => Reference.release x.val.pair.key x.val.mem
    | 3 => Reference.release x.val.pair.value x.val.mem
    | 4 => Reference.release x.val.t.owner x.val.mem
    | _ => x.val.mem

private abbrev world b := World.structured (env b)
private def pat (kind : Query) (b : Bool) : Pattern Mark Part :=
  let start (v : Part) : Pattern Mark Part :=
    ⟨#[.object owner,.vacant],true,#[.vacant,.object v],0⟩
  let read (v : Part) (n : Slot) : Pattern Mark Part :=
    let ref := Symbol.object (.ref v)
    ⟨#[ref,.vacant],true,#[ref,n],0⟩
  let len (v : Part) := read v (reg .len)
  let next (v w : Part) : Pattern Mark Part :=
    ⟨frame v,b,if b then #[.object w,obj .key,obj .value] else frame v,0⟩
  let empty (v : Part) : Pattern Mark Part :=
    let a := #[.object v]
    ⟨a,!b,if b then a else #[.vacant],if b then 0 else 1⟩
  let holder : Frame := #[.object (wrap current),.vacant]
  let side (name : Data) (m : Nat) : Pattern Mark Part :=
    ⟨holder,b,if b then #[.object (wrap advanced),obj name] else holder,if b then m else 0⟩
  let fresh := bank .row (.word (.lit 0))
  match kind with
  | .mapLen => len owner
  | .capacity => read owner (reg .capacity)
  | .isEmpty => read owner (.word (.lit (if b then 0 else 1)))
  | .releaseMap => empty owner
  | .dropMap => ⟨#[.object owner],true,#[.vacant],4⟩
  | .start => start fresh
  | .wrap => start (wrap fresh)
  | .len => len current
  | .wrappedLen => len (wrap current)
  | .next => next current advanced
  | .wrappedNext => next (wrap current) (wrap advanced)
  | .empty => empty current
  | .wrappedEmpty => empty (wrap current)
  | .finish => ⟨holder,!b,if b then holder else #[.vacant,.object (bank .row (num .reset))],0⟩
  | .pairs => ⟨holder,true,#[.vacant,.object current],0⟩
  | .key => side .key 3
  | .value => side .value 2

private theorem hit (x : Input b) : x.val.hit.isSome = b.isSome := by
  simpa [classify] using congrArg Option.isSome x.property

private theorem resident (x : Input b) : decide (x.val.t.len≠0) = b.isSome := by
  rw [x.val.count,←x.val.present];exact hit x

private theorem meaning (kind : Query) (b : Option Bool) (x : Input b) :
    (pat kind b.isSome).eval (world b x)=spec kind x.val := by
  have h := hit x
  cases kind <;> try rfl
  case isEmpty =>
    cases b
    · have z : x.val.t.len=0 := by simpa using resident x
      simp only [spec,if_pos z];rfl
    · have nz := of_decide_eq_true (resident x)
      simp only [spec,if_neg nz];rfl
  all_goals cases b
  all_goals first
    | have no : x.val.hit=none := by cases e:x.val.hit <;> simp_all
      have after : x.val.after=x.val := by simp [Cursor.after,no]
      simp only [spec,transfer,no,after];rfl
    | have hit : x.val.hit=some x.val.pair := by cases e:x.val.hit <;> simp_all [Cursor.pair]
      simp only [spec,transfer,hit];rfl

private theorem exhausted (x : Input b) : IR.Cmp.eq.eval x.val.t.len.toUInt64 0 = !b.isSome := by
  have fit : x.val.t.len < UInt64.size := x.val.count.symm ▸ x.val.left_fit
  apply Bool.eq_iff_iff.mpr
  simp [IR.Cmp.eval,←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' fit,←resident x]

private def end_ (b : Option Bool) (f : Frame) (i) (h : f.object? i=some (.atom .row)) :
    Adapter.Effect (world b) (.releaseEmpty i) f 0 := match b with
  | some first => ⟨false,f,0,fun x => by
    have nz := of_decide_eq_true (resident x)
    have src : liveAt ((world (some first) x).slots f) i=.ok x.val.t.row := (world (some first) x).held h
    simp [runOp,src,MapScan.Table.row,nz,bind,Except.bind,pure,Except.pure]⟩
  | none => ⟨true,f.set! i .vacant,1,fun x => by
    have z : x.val.t.len=0 := by simpa using resident x
    have src : liveAt ((world none x).slots f) i=.ok x.val.t.row := (world none x).held h
    simp only [runOp,src,MapScan.Table.row,MapScan.Table.cells,z,Array.size_map,Env.put,bind,Except.bind,pure,Except.pure];rfl⟩

private def indexed (f : Frame) (i) (b : Option Bool) :
    Option (PLift (∀ x : Input b, readIndexed ((world b x).slots f) i = .ok (x.val.t.len,x.val.t.cells))) :=
  if h : f.object? i=some (.atom .row) ∨ f.object? i=some (.ref (.atom .row)) then
    some ⟨fun x => by rcases h with hit|hit <;> rw [readIndexed,(world b x).held hit] <;> rfl⟩ else none

private theorem present (x : Input (some first)) : x.val.hit.isSome := hit x

private theorem same (x : Input (some first)) : (x.val.start.toNat == x.val.pos) = first := by
  have h := x.property
  unfold classify at h
  cases hit : x.val.hit <;> simp_all

private theorem item (x : Input (some first)) : x.val.t.item x.val.pos = some x.val.pair := by
  have h := present x
  change x.val.hit = _
  cases e : x.val.hit <;> simp_all [Cursor.pair]

private theorem earlier (x : Input (some false)) : x.val.start.toNat < x.val.pos := by
  have h := (x.val.found (present x)).1
  have ne : x.val.start.toNat ≠ x.val.pos := by simpa using same x
  omega

private theorem initial (x : Input (some first)) : x.val.t.cells[x.val.start.toNat]?.join.isSome = first := by
  rw [MapScan.Table.at,Option.isSome_map']
  cases first
  · rw [x.val.first.2 _ (Nat.le_refl _) (earlier x)];rfl
  · rw [beq_iff_eq.mp (same x),item];rfl

private theorem skip (h : i<xs.size) (hole : xs[i]?.join=none) :
    IndexedBuffer.findOccupied xs i xs.size = IndexedBuffer.findOccupied xs (i+1) xs.size := by
  unfold IndexedBuffer.findOccupied
  simp only [Nat.min_self,show xs.size-i=(xs.size-(i+1))+1 by omega,IndexedBuffer.findIndex?,
    Bool.false_eq_true,↓reduceIte,hole,Option.isSome_none]

private theorem found (x : Input (some false)) :
    IndexedBuffer.findOccupied x.val.t.cells (x.val.start.toNat+1) x.val.t.width = x.val.pos := by
  have size : x.val.t.cells.size=x.val.t.width := Array.size_map ..
  have bound := (x.val.found (present x)).2
  have gap := earlier x
  have hole : x.val.t.cells[x.val.start.toNat]?.join=none := by simpa using initial x
  unfold MapScan.Request.pos
  rw [←size,skip (by omega) hole]

private def residentMark (first : Bool) := if first then Mark.pos else .index

private theorem address (x : Input (some first)) :
    (world (some first) x).scalar (residentMark first) = x.val.pos.toUInt64 := by
  cases first
  · rfl
  · change x.val.start = _
    rw [←beq_iff_eq.mp (same x)];simp

private def bucket : Part := .tuple [num .hash,.atom .key,.atom .value]

private def primitive (b : Option Bool) (op : Op) (f : Frame) (m : Nat) : Option (Adapter.Effect (world b) op f m) :=
  match b,op with
  | b,.drop i =>
    f.release? (.atom .key) 0 2 (fun _ => rfl) <|>
    f.release? (.atom .value) 0 3 (fun _ => rfl) <|>
    f.release? owner 0 4 (fun _ => rfl) <|>
    structured? (env b) (.drop i) f m
  | b,.slen n i => do
    let h ← indexed f i b
    return ⟨true,f.set! n (reg .len),m,fun x => by
      simp only [runOp,Env.put,h.down x,bind,Except.bind,pure,Except.pure];rfl⟩
  | b,.scap n i => do
    let h ← indexed f i b
    return ⟨true,f.set! n (reg .width),m,fun x => by
      simp only [runOp,Env.put,h.down x,MapScan.Table.cells,Array.size_map,bind,Except.bind,pure,Except.pure];rfl⟩
  | b,.releaseEmpty i => if h : f.object? i=some (.atom .row) ∧ m=0 then some (h.2 ▸ end_ b f i h.1) else none
  | some first,.shas i a => do
    let row ← indexed f i (some first)
    if h : f.number? a = some (.ref .pos) then
      return ⟨first,f,m,fun x => by
        have at_ : readArg ((world _ x).slots f) a = .ok x.val.start := (world _ x).arg h
        simp only [runOp,row.down x,at_,initial,bind,Except.bind,pure,Except.pure]⟩
    none
  | some first,.sfind dest i a b => do
    let row ← indexed f i (some first)
    if h : first=false ∧ f.number? a = some (.ref .seek) ∧ f.number? b = some (.ref .width) then
      return ⟨true,f.set! dest (reg .index),m,fun x => by
        cases h.1
        have lo : readArg ((world _ x).slots f) a = .ok (x.val.start.toNat+1).toUInt64 := (world _ x).arg h.2.1
        have hi : readArg ((world _ x).slots f) b = .ok x.val.t.width.toUInt64 := (world _ x).arg h.2.2
        have fit : x.val.t.width < UInt64.size := x.val.t.fits
        have bound : x.val.start.toNat+1 < UInt64.size :=
          Nat.lt_of_le_of_lt (earlier x) (Nat.lt_trans (x.val.found (present x)).2 fit)
        simp only [runOp,row.down x,lo,hi,UInt64.toNat_ofNat_of_lt' fit,UInt64.toNat_ofNat_of_lt' bound,
          found,Env.put,bind,Except.bind,pure,Except.pure];rfl⟩
    none
  | some first,.stake i a dest => do
    let row ← indexed f i (some first)
    if h : f.number? a = some (.ref (residentMark first)) then
      return ⟨true,(f.set! i (obj .after)).set! dest (.object bucket),m,fun x => by
        have at_ : readArg ((world _ x).slots f) a = .ok x.val.pos.toUInt64 := by rw [←address x]; exact (world _ x).arg h
        have fit := Nat.lt_trans (x.val.found (present x)).2 x.val.t.fits
        have after : x.val.after.t.row = .indexed (x.val.t.len-1) (x.val.t.cells.set! x.val.pos none) := by
          rw [Cursor.after,dif_pos (present x),Cursor.row]
        simp only [runOp,row.down x,at_,UInt64.toNat_ofNat_of_lt' fit,MapScan.Table.at,item,Option.map_some,
          Env.put,bind,Except.bind,pure,Except.pure,←after];rfl⟩
    none
  | b,other => structured? (env b) other f m

private def reader (p : Checked) (b) : Reader (world b) p where
  primitive := primitive b
  compare op a l := match op,a,l with
    | .eq,.ref .len,.lit 0 => some ⟨!b.isSome,exhausted⟩
    | _,_,_ => none
  calculate op a l := match b,op,a,l with
    | _,.shr,.ref .width,.lit 2 => some ⟨.ref .quarter,fun _ => rfl⟩
    | _,.sub,.ref .width,.ref .quarter => some ⟨.ref .capacity,fun x => WordMap.room_op x.val.t.fits⟩
    | _,.sub,.ref .width,.lit 1 => some ⟨.ref .reset,fun _ => rfl⟩
    | some first,.add,.ref v,.lit 1 =>
      if h : v = residentMark first then some ⟨.ref .stop,fun x => by
        change (world _ x).scalar v + 1 = x.val.after.start
        rw [h,address,Cursor.after,dif_pos (present x)]
        change _ = x.val.stop.toUInt64
        simp [MapScan.Request.stop,present x]⟩
      else if p : v = .pos then some ⟨.ref .seek,fun x => by subst v;exact (by simp : x.val.start+1=(x.val.start.toNat+1).toUInt64)⟩
      else none
    | _,_,_,_ => none

def paths (kind : Query) (p : Checked) : Cases (spec kind) (Option Bool) Mark Part p :=
  ⟨[none,some true,some false],by rintro (_|(_|_)) <;> simp,classify,world,fun k => pat kind k.isSome,
    meaning kind,reader p⟩

def certify? (kind : Query) (p : Checked) (q : CheckedProc) :=
  (paths kind p).certify? q

end Vive.Core.Reference.Library.MapInto
