-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Primitive.Eval
import Vive.Core.Reference.Library.WordMap.Edit

/-! Reference primitive effects on the map backing. A hit
    transfers one complete bucket and adjusts the occupancy count. -/
namespace Vive.Core.Reference.Library.WordMap

namespace Backing
open Table
variable [KeyForm K] {fields : Pair K → List Value} {t : Table K} {x : Pair K} {s : Slots} {j : Nat}

theorem indexed (h : liveAt s a = .ok (t.backing fields)) : readIndexed s a = .ok (t.len,t.records fields) := by
  rw [readIndexed,h]; rfl

theorem vacant (lt : i < t.width) (hole : t.at? i = none) : (t.records fields)[i]? = some none := by
  have le : i < (t.records fields).size := by simpa using lt
  have h := t.records_at i fields
  rw [hole,getElem?_pos (t.records fields) i le] at h
  rw [getElem?_pos (t.records fields) i le]
  exact congrArg some h

theorem take (store : liveAt s a = .ok (t.backing fields)) (index : readArg s arg = .ok j.toUInt64)
    (fit : j < 2^64) (hit : t.at? j = some x) :
    runOp policy s m (.stake a arg dst) = .ok ⟨true,(s.set! a ((t.put j none).backing fields)).set! dst (x.bucket fields),m⟩ := by
  rw [erase_backing hit]
  simp only [runOp,indexed store,index,UInt64.toNat_ofNat_of_lt' fit,records_at,hit,Option.map_some,
    bind,Except.bind,pure,Except.pure]
  rfl

theorem give (store : liveAt s a = .ok (t.backing fields)) (index : readArg s arg = .ok j.toUInt64)
    (fit : j < 2^64) (lt : j < t.width) (hole : t.at? j = none) (take : liveAt s item = .ok (x.bucket fields)) :
    runOp policy s m (.sput a arg item) = .ok ⟨true,(s.set! item none).set! a ((t.put j x).backing fields),m⟩ := by
  rw [insert_backing lt hole]
  simp only [runOp,indexed store,index,UInt64.toNat_ofNat_of_lt' fit,vacant lt hole,take,
    bind,Except.bind,pure,Except.pure]

theorem borrow (store : liveAt s a = .ok (t.backing fields)) (index : readArg s arg = .ok j.toUInt64)
    (fit : j < 2^64) :
    runOp policy s m (.borrowCell dst a arg) =
      .ok (match t.at? j with
        | some x => ⟨true,s.set! dst (some (.reference (x.bucket fields))),m⟩
        | none => ⟨false,s,m⟩) := by
  simp only [runOp,store,backing,index,UInt64.toNat_ofNat_of_lt' fit,records_at,bind,Except.bind,pure,Except.pure]
  cases t.at? j <;> rfl

theorem occupied (atSlot : t.at? i = some x) : (t.records fields)[i]? = some (some (x.bucket fields)) := by
  apply Option.join_eq_some.mp
  rw [records_at _ _ fields,atSlot]; rfl

variable {u : Table K} {i : Nat}

theorem smove (src : liveAt s a = .ok (t.backing fields)) (dst : liveAt s b = .ok (u.backing fields)) (diff : a ≠ b)
    (from_ : readArg s fromArg = .ok i.toUInt64) (dest : readArg s toArg = .ok j.toUInt64)
    (lo : i < 2^64) (hi : j < 2^64) (hit : t.at? i = some x) (lt : j < u.width) (hole : u.at? j = none) :
    runOp policy s m (.smove a fromArg b toArg) =
      .ok ⟨true,(s.set! a ((t.put i none).backing fields)).set! b ((u.put j x).backing fields),m⟩ := by
  rw [erase_backing hit,insert_backing lt hole]
  simp only [runOp,indexed src,indexed dst,from_,dest,UInt64.toNat_ofNat_of_lt' lo,UInt64.toNat_ofNat_of_lt' hi,
    occupied hit,vacant lt hole,beq_iff_eq,diff,↓reduceIte,bind,Except.bind,pure,Except.pure]; rfl

theorem blocked (src : liveAt s a = .ok (t.backing fields)) (dst : liveAt s b = .ok (u.backing fields))
    (from_ : readArg s fromArg = .ok value) (dest : readArg s toArg = .ok j.toUInt64)
    (hi : j < 2^64) (used : u.at? j = some x) :
    runOp policy s m (.smove a fromArg b toArg) = .ok ⟨false,s,m⟩ := by
  simp only [runOp,indexed src,indexed dst,from_,dest,UInt64.toNat_ofNat_of_lt' hi,occupied used,
    bind,Except.bind,pure,Except.pure]
  cases (t.records fields)[value.toNat]?.join <;> rfl

theorem sinit (cap : readArg s arg = .ok j.toUInt64) (fit : j < 2^64)
    (res : Reference.request policy m j = (ok,final)) :
    runOp policy s m (.sinit a arg) =
      .ok ⟨ok,if ok then s.set! a ((blank j K).backing fields) else s,final⟩ := by
  simp only [runOp,cap,UInt64.toNat_ofNat_of_lt' fit,res,blank_backing,bind,Except.bind,pure,Except.pure]
  cases ok <;> rfl

theorem release_empty (src : liveAt s a = .ok (t.backing fields)) (empty : t.len = 0) :
    runOp policy s m (.releaseEmpty a) = .ok ⟨true,s.set! a none,t.disposed m⟩ := by
  simp [runOp,src,backing,empty,disposed,bind,Except.bind,pure,Except.pure]

end Backing

namespace Table
variable [KeyForm K] {read : Pair K → Value} {t : Table K} {x : Pair K} {s : Slots} {j : Nat}

theorem indexed (h : liveAt s a = .ok (t.storage read)) : readIndexed s a = .ok (t.len,t.buckets read) :=
  Backing.indexed (fields:=binding read) h

theorem vacant (lt : i < t.width) (hole : t.at? i = none) : (t.buckets read)[i]? = some none :=
  Backing.vacant (fields:=binding read) lt hole

theorem take (store : liveAt s a = .ok (t.storage read)) (index : readArg s arg = .ok j.toUInt64)
    (fit : j < 2^64) (hit : t.at? j = some x) :
    runOp policy s m (.stake a arg dst) = .ok ⟨true,(s.set! a ((t.put j none).storage read)).set! dst (x.record read),m⟩ :=
  Backing.take (fields:=binding read) store index fit hit

theorem give (store : liveAt s a = .ok (t.storage read)) (index : readArg s arg = .ok j.toUInt64)
    (fit : j < 2^64) (lt : j < t.width) (hole : t.at? j = none) (take : liveAt s item = .ok (x.record read)) :
    runOp policy s m (.sput a arg item) = .ok ⟨true,(s.set! item none).set! a ((t.put j x).storage read),m⟩ :=
  Backing.give (fields:=binding read) store index fit lt hole take

theorem borrow (store : liveAt s a = .ok (t.storage read)) (index : readArg s arg = .ok j.toUInt64)
    (fit : j < 2^64) :
    runOp policy s m (.borrowCell dst a arg) =
      .ok (match t.at? j with
        | some x => ⟨true,s.set! dst (some (.reference (x.record read))),m⟩
        | none => ⟨false,s,m⟩) :=
  Backing.borrow (fields:=binding read) store index fit

theorem occupied (atSlot : t.at? i = some x) : (t.buckets read)[i]? = some (some (x.record read)) :=
  Backing.occupied (fields:=binding read) atSlot

theorem exchange (hold : liveAt s a = .ok (t.storage read)) (index : readArg s arg = .ok j.toUInt64)
    (fit : j < 2^64) (hit : t.at? j = some x) (v : liveAt s item = .ok (read ⟨x.key,value⟩)) :
    runOp policy s m (.exchangeField a arg 2 item) =
      .ok ⟨true,(s.set! a ((t.put j (some ⟨x.key,value⟩)).storage read)).set! item (some (read x)),m⟩ := by
  rw [replace_storage hit]
  simp only [runOp,indexed hold,index,UInt64.toNat_ofNat_of_lt' fit,occupied hit,v,Option.join,Pair.record,
    bind,Except.bind,pure,Except.pure]
  rfl

end Table

end Vive.Core.Reference.Library.WordMap
