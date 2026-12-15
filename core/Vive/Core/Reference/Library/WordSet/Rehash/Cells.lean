-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Rehash.Directory

/-! The dense loop borrows without moving the resident. The
    compacting loop attempts the current slot, skips a hole or
    moves its payload into the new dense prefix. -/
namespace Vive.Core.Reference.Library.WordSet.Rehash
variable {K : Type} [Key K]

open Adapter
open WordDeque (Image)
variable {f : Frame}
private theorem holds (x : Point K d k) (h : f.object? j=some .src) : Image.Holds ((scan K k x).slots f) j x.val.orig :=
  .inl ((scan K k x).held h)
private theorem arg (x : Point K d k) (h : f.number? a=some (.ref .i)) :
    readArg ((scan K k x).slots f) a=.ok x.val.i.toUInt64 := (scan K k x).arg h
private theorem fits (x : Live K d) : x.val.i < x.val.orig.cap := x.val.inRange (by rw [picked x]; cases d <;> decide)
private theorem resident (x : Live K d) : x.val.orig.cell x.val.i=some x.val.key := x.val.resident (picked x)
private theorem borrow (x : Live K true) (h : f.object? j=some .src) (a : f.number? p=some (.ref .i)) :
    let e := live K true x
    runOp policy (e.slots f) m (.borrowCell i j p)=.ok ⟨true,e.slots (f.set! i (obj .key)),m⟩ := by
  have v : x.val.orig.cells[x.val.i.toUInt64.toNat]?=some (some (WordDeque.Resident.value x.val.key)) := by
    rw [UInt64.toNat_ofNat_of_lt' x.val.bound,x.val.orig.read _ (fits x),resident x]; rfl
  dsimp only; rw [(holds x h).borrow (arg x a) v,Env.put]; rfl
private theorem take (x : Live K false) (h : f.object? j=some .src) (a : f.number? p=some (.ref .i)) :
    let e := live K false x
    runOp policy (e.slots f) m (.stake j p i)=.ok ⟨true,e.slots ((f.set! j (obj .taken)).set! i (obj .held)),m⟩ := by
  have ad := Image.Address.ofWord (arg x a) x.val.bound
  dsimp only; rw [(holds x h).take ad (fits x) (resident x),Env.put,Env.put]; rfl
private theorem skip (x : Point K false .gap) (h : f.object? j=some .src) (a : f.number? p=some (.ref .i)) :
    let e := scan K .gap x
    runOp policy (e.slots f) m (.stake j p i)=.ok ⟨false,e.slots f,m⟩ := by
  have lt := x.val.inRange (by rw [picked x]; decide)
  have empty := x.val.absent (picked x)
  simp only [runOp,(holds x h).indexed,arg x a,UInt64.toNat_ofNat_of_lt' x.val.bound,x.val.orig.read _ lt,empty,
    bind,Except.bind,pure,Except.pure]; rfl
private theorem put (x : Live K false) (h : f.object? j=some .cells) (a : f.number? p=some (.ref .j))
    (b : f[i]?=some (obj .held)) :
    let e := live K false x
    runOp policy (e.slots f) m (.sput j p i)=.ok ⟨true,e.slots ((f.set! i .vacant).set! j (obj .put)),m⟩ := by
  let e := live K false x
  let y := x.val
  have cells : Image.Holds (e.slots f) j y.acc.row := .inl (e.held h)
  have le : y.acc.top<y.acc.cap := y.spare (picked x)
  have addr : Image.Address (e.slots f) p y.acc.top := .ofWord (e.arg a) (Nat.lt_trans le (cap_fit y.valid.valid.fits))
  have blank : y.acc.row.cell y.acc.top=none := by rw [←y.index]; exact Supply.old y.valid.valid
  have key : liveAt (e.slots f) i=.ok (WordDeque.Resident.value y.key) := e.live b rfl
  dsimp only; rw [cells.put addr le blank key,Env.put,Env.put]; rfl
private theorem drop (x : Live K true) (h : f.object? i=some .key) :
    let e := live K true x
    runOp policy (e.slots f) m (.drop i)=.ok ⟨true,e.slots (f.set! i .vacant),m⟩ := by
  have key : liveAt ((live K true x).slots f) i=.ok (.reference (WordDeque.Resident.value x.val.key)) := (live K true x).held h
  simp only [runOp,key,Env.put,release,bind,Except.bind,pure,Except.pure]; rfl
def payload? (k : Kind d) (op : Op) (f : Frame) (m) : Option (Adapter.Effect (scan K k) op f m) :=
  match d,k,op with
  | true,.word,.borrowCell i j p =>
    if h : f.object? j=some .src ∧ f.number? p=some (.ref .i) then
      some ⟨true,f.set! i (obj .key),m,fun x => borrow x h.1 h.2⟩ else none
  | true,.word,.drop i =>
    if h : f.object? i=some .key then some ⟨true,f.set! i .vacant,m,fun x => drop x h⟩ else none
  | false,.gap,.stake j p _ =>
    if h : f.object? j=some .src ∧ f.number? p=some (.ref .i) then
      some ⟨false,f,m,fun x => skip x h.1 h.2⟩ else none
  | false,.word,.stake j p i =>
    if h : f.object? j=some .src ∧ f.number? p=some (.ref .i) then
      some ⟨true,(f.set! j (obj .taken)).set! i (obj .held),m,fun x => take x h.1 h.2⟩ else none
  | _,.word,.endLoans loans => some ⟨true,f.clear loans,m,fun _ => by
      simp only [runOp,Env.clear,pure,Except.pure];rfl⟩
  | false,.word,.borrow i j ⟨false,[]⟩ =>
    if h : f.object? j=some .held then
      some ⟨true,f.set! i (obj .key),m,fun x => by
        simp only [runOp,readPlace,readRoot,(live K false x).held h,Env.put,bind,Except.bind,pure,Except.pure]
        rfl⟩ else none
  | false,.word,.sput j p i =>
    if h : f.object? j=some .cells ∧ f.number? p=some (.ref .j) ∧ f[i]?=some (obj .held) then
      some ⟨true,(f.set! i .vacant).set! j (obj .put),m,fun x => put x h.1 h.2.1 h.2.2⟩ else none
  | _,.word,o => store? _ o f m
  | _,_,_ => none

end Vive.Core.Reference.Library.WordSet.Rehash
