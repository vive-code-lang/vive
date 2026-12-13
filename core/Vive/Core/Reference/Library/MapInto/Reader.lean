-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.MapInto.Transfer
import Vive.Core.Reference.Library.Adapter.Structure

/-! Follow actual calls, transfers and releases in the selected workers.
    The pair-transfer summary is checked against its own procedure. -/
namespace Vive.Core.Reference.Library.MapInto
open Adapter

inductive Mark where | pos | stop | len | width | quarter | capacity | mask | reset deriving DecidableEq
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
private def live (x : Cursor) := x.hit.isSome
private abbrev Input (b) := Sample live b

private def env (b) (x : Input b) : Env Mark Data where
  scalar
    | .pos => x.val.start | .stop => x.val.after.start | .len => x.val.t.len.toUInt64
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

private theorem resident (x : Input b) : decide (x.val.t.len≠0) = b := by
  rw [x.val.count,←x.val.present];exact x.property

private theorem meaning (kind : Query) (b : Bool) (x : Input b) :
    (pat kind b).eval (world b x)=spec kind x.val := by
  have h : x.val.hit.isSome=b := x.property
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

private def useTake (b) (c : Implementation transfer p q) :
    Summary (world b) p (entry (world b) q (frame current)) 0 :=
  ⟨b,(pat .next b).out,0,c.cost,false,fun x => by
    have h := c.executes x.val
    have e : (pat .next b).eval (world b x)=transfer x.val := meaning .next b x
    rw [←e] at h;exact h,by intro n;contradiction⟩

private def worker [DecidableEq Instr] (b : Bool) (p : Checked) : Summarize (world b) p := fun q f m => do
  if h : f=frame current ∧ m=0 then
    let c ← transfer? p q
    return h.1 ▸ h.2 ▸ useTake b c
  none

private theorem exhausted (x : Input b) : IR.Cmp.eq.eval x.val.t.len.toUInt64 0 = !b := by
  have fit : x.val.t.len < UInt64.size := x.val.count.symm ▸ x.val.left_fit
  apply Bool.eq_iff_iff.mpr
  simp [IR.Cmp.eval,←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' fit,←resident x]

private def end_ (b : Bool) (f : Frame) (i) (h : f.object? i=some (.atom .row)) :
    Adapter.Effect (world b) (.releaseEmpty i) f 0 := match b with
  | true => ⟨false,f,0,fun x => by
    have nz := of_decide_eq_true (resident x)
    have src : liveAt ((world true x).slots f) i=.ok x.val.t.row := (world true x).held h
    simp [runOp,src,MapScan.Table.row,nz,bind,Except.bind,pure,Except.pure]⟩
  | false => ⟨true,f.set! i .vacant,1,fun x => by
    have z : x.val.t.len=0 := by simpa using resident x
    have src : liveAt ((world false x).slots f) i=.ok x.val.t.row := (world false x).held h
    simp only [runOp,src,MapScan.Table.row,MapScan.Table.cells,z,Array.size_map,Env.put,bind,Except.bind,pure,Except.pure];rfl⟩

private def indexed (f : Frame) (i) (b : Bool) :
    Option (PLift (∀ x : Input b, readIndexed ((world b x).slots f) i = .ok (x.val.t.len,x.val.t.cells))) :=
  if h : f.object? i=some (.atom .row) ∨ f.object? i=some (.ref (.atom .row)) then
    some ⟨fun x => by rcases h with hit|hit <;> rw [readIndexed,(world b x).held hit] <;> rfl⟩ else none

private def freeing (b : Bool) (f : Frame) (m i : Nat) (v : Part) (next : Nat)
    (post : ∀ x : Input b, Reference.release ((world b x).object v) x.val.mem = (world b x).memory next) :
    Option (Adapter.Effect (world b) (.drop i) f m) :=
  if h : f.object? i=some v ∧ m=0 then
    some ⟨true,f.set! i .vacant,next,fun x => by
      simp only [runOp,(world b x).held h.1,h.2,Env.put,bind,Except.bind,pure,Except.pure,←post];rfl⟩
  else none

private def primitive (b : Bool) (op : Op) (f : Frame) (m : Nat) : Option (Adapter.Effect (world b) op f m) :=
  match op with
  | .drop i =>
    freeing b f m i (.atom .key) 2 (fun _ => rfl) <|>
    freeing b f m i (.atom .value) 3 (fun _ => rfl) <|>
    freeing b f m i owner 4 (fun _ => rfl) <|>
    structured? (env b) (.drop i) f m
  | .slen n i => do
    let h ← indexed f i b
    return ⟨true,f.set! n (reg .len),m,fun x => by
      simp only [runOp,Env.put,h.down x,bind,Except.bind,pure,Except.pure];rfl⟩
  | .scap n i => do
    let h ← indexed f i b
    return ⟨true,f.set! n (reg .width),m,fun x => by
      simp only [runOp,Env.put,h.down x,MapScan.Table.cells,Array.size_map,bind,Except.bind,pure,Except.pure];rfl⟩
  | .releaseEmpty i => if h : f.object? i=some (.atom .row) ∧ m=0 then some (h.2 ▸ end_ b f i h.1) else none
  | other => structured? (env b) other f m

private def rules [DecidableEq Instr] (p : Checked) (b) : Reader (world b) p where
  worker := worker b p
  primitive := primitive b
  compare op a l := match op,a,l with
    | .eq,.ref .len,.lit n => if h : n=0 then some ⟨!b,fun x => by subst n;exact exhausted x⟩ else none
    | _,_,_ => none
  calculate op a l := match op,a,l with
    | .shr,.ref .width,.lit n => if h : n=2 then some ⟨.ref .quarter,fun _ => by subst n;rfl⟩ else none
    | .sub,.ref .width,.ref .quarter => some ⟨.ref .capacity,fun x => WordMap.room_op x.val.t.fits⟩
    | .sub,.ref .width,.lit n => if h : n=1 then some ⟨.ref .reset,fun _ => by subst n;rfl⟩ else none
    | _,_,_ => none

def paths [DecidableEq Instr] (kind : Query) (p : Checked) : Cases (spec kind) Bool Mark Part p :=
  ⟨[false,true],by decide,live,world,pat kind,meaning kind,rules p⟩
def certify? [DecidableEq Instr] (kind : Query) (p : Checked) (q : CheckedProc) :=
  (paths kind p).certify? q

end Vive.Core.Reference.Library.MapInto
