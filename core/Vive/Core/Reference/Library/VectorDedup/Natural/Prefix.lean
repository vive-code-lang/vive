-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VectorDedup.Natural.Compact

/-! Read pairs in the original vector up to the first equal pair. -/
namespace Vive.Core.Reference.Library.VectorDedup.Natural
open Machine

abbrev Input := Residents

def Input.reply (i : Input) (pos : Option Nat := none) : Slots := #[some i.ref,position pos]

def Input.start (i : Input) (pos : Option Nat) (loan : Bool) : Slots :=
  #[some i.vector,none,none,none,position pos,none,if loan then some i.ref else none,none,none,none,none]

def Input.resume (i : Input) (q : CheckedProc) (pos : Option Nat) : Frame :=
  ⟨q,if pos.isSome then 34 else 35,i.start pos true⟩

def Input.layout (i : Input) (kept : List Value) : Compact.Layout :=
  ⟨i.cap,kept.length.toUInt64⟩

namespace Resume
variable (g : Certificate p q) (i : Input)

private theorem end_ (pos : Option Nat) : runOp pol (i.start pos true) m (.endLoans [6]) =
    .ok ⟨true,i.start pos false,m⟩ := rfl

include g

theorem unique : Returns p pol 2 (i.resume q none) m true (slots i.cap i.items) m :=
  ⟨_,(step (g.body.site 35) (end_ i none)).trans (ret (g.body.site 32)),rfl⟩

theorem duplicate (kept : List Value) (present : i.items = kept ++ x::y::xs)
    (tail_ : Returns p pol fuel ⟨q,6,(i.layout kept).live ⟨kept.toArray,1,x,xs⟩⟩ (release y m) true out e) :
    Returns p pol (fuel+5) (i.resume q (some kept.length)) m true out e := by
  have small : kept.length < i.items.length := by simp [present]
  have fit := Nat.lt_trans small i.fit
  let l := i.layout kept
  let c := Core.Compaction.mk kept.toArray 0 (x::y::xs)
  let s := i.start (some kept.length) false
  let t := l.frame c
  let u := l.live ⟨kept.toArray,0,x,y::xs⟩
  have partition : Core.Compaction.startAt i.items.toArray kept.length = c := by
    simp [Core.Compaction.startAt,present,c]
  have open_ : runOp pol s m (.compactOpen 1 0 (.reg 4)) = .ok ⟨true,t,m⟩ := by
    rw [compactOpen_at _ _ _ _ _ i.cap i.items.toArray _ kept.length.toUInt64 rfl rfl,
      UInt64.toNat_ofNat_of_lt' fit,if_pos (by simpa using Nat.le_of_lt small),partition]
    rfl
  have left : runOp pol t m (.compactNext 1 2) = .ok ⟨true,u,m⟩ := rfl
  have right : runOp pol u m (.compactNext 1 3) = .ok ⟨true,l.pair ⟨kept.toArray,0,x,xs⟩ y,m⟩ := rfl
  have free : runOp pol (l.pair ⟨kept.toArray,0,x,xs⟩ y) m (.drop 3) =
      .ok ⟨true,l.live ⟨kept.toArray,1,x,xs⟩,release y m⟩ := rfl
  have pair_ := ((tail_.before (step (g.body.site 5) free)).before (step (g.body.site 4) right)).before
    (step (g.body.site 3) left)
  exact (pair_.before (step (g.body.site 2) open_)).before (step (g.body.site 34) (end_ i _))

end Resume

namespace Prefix
variable (g : Certificate p q) (i : Input)

def pc (side : Bool) := if side then 12 else 1

def entry (i : Input) (j : Nat) (flag prior : Option Value) : Slots :=
  #[some i.ref,none,none,none,flag,prior,word (j+1).toUInt64]

theorem start (rest : Returns p pol n ⟨g.seek.proc,1,entry i 0 none none⟩ m ok out m) :
    Returns p pol (n+1) (frame g.seek.proc i.reply) m ok out m := by
  rw [frame,entry_vacant_locals g.scan.vacant]
  exact rest.before (step (ok:=true) (g.scan.site 0) rfl)

variable (side : Bool)

theorem readSite : g.seek.proc.code[pc side]? = some (.step (.borrowCell 3 0 (.reg 6)) (pc side+1) 25) := by
  cases side <;> exact g.scan.site _

theorem exhausted (flag prior : Option Value) (fit : j+1 < UInt64.size) (miss : i.items[j+1]? = none) :
    Returns p pol 2 ⟨g.seek.proc,pc side,entry i j flag prior⟩ m false i.reply m := by
  let s := entry i j flag prior
  have stop : runOp pol s m (.borrowCell 3 0 (.reg 6)) = .ok ⟨false,s,m⟩ := by
    rw [borrow i rfl rfl fit,miss]
  exact ⟨s,(step (readSite g side) stop).trans (ret (g.scan.site 25)),rfl⟩

theorem compare {same : Bool} (flag prior : Option Value) (present : i.items = kept ++ x::y::xs)
    (c : Compares g.cmp pol m x y same n)
    (rest : Returns p pol fuel ⟨g.seek.proc,if same then pc side+8 else pc side+10,
      entry i kept.length (word (bit same)) (word kept.length.toUInt64)⟩ m tag out m) :
    Returns p pol (n+fuel+8) ⟨g.seek.proc,pc side,entry i kept.length flag prior⟩ m tag out m := by
  let j := kept.length
  let s := entry i j flag prior
  let t := s.set! 3 (view y)
  let u := t.set! 5 (word j.toUInt64)
  let pair (f : Option Value) : Slots := #[some i.ref,none,view x,view y,f,word j.toUInt64,word (j+1).toUInt64]
  let seed := pair (word 1)
  let back := pair (word (bit same))
  let done_ := entry i j (word (bit same)) (word j.toUInt64)
  obtain ⟨fit,cell⟩ := i.next present
  have later : runOp pol s m (.borrowCell 3 0 (.reg 6)) = .ok ⟨true,t,m⟩ := by
    rw [borrow i rfl rfl fit,cell];rfl
  have sub : runOp pol t m (.bin .sub 5 (.reg 6) (.lit 1)) = .ok ⟨true,u,m⟩ := by
    have eq : (j+1).toUInt64-1 = j.toUInt64 := by
      rw [show (j+1).toUInt64 = j.toUInt64+1 from UInt64.ofNat_add j 1,UInt64.add_sub_cancel]
    unfold u;rw [←eq];rfl
  have earlier : runOp pol u m (.borrowCell 2 0 (.reg 5)) = .ok ⟨true,pair flag,m⟩ := by
    rw [borrow i (j:=j) rfl rfl (by unfold j;omega),show i.items[j]? = some x by simp [present,j]];rfl
  have set_ : runOp pol (pair flag) m (.set 4 (.lit 1)) = .ok ⟨true,seed,m⟩ := rfl
  have left : runOp pol back m (.drop 2) = .ok ⟨true,back.set! 2 none,m⟩ := drop_ref (v:=x) rfl
  have right : runOp pol (back.set! 2 none) m (.drop 3) = .ok ⟨true,done_,m⟩ := drop_ref (v:=y) rfl
  have test : runOp pol done_ m (.cmp .eq (.reg 4) (.lit 0)) = .ok ⟨!same,done_,m⟩ := by cases same <;> rfl
  let at_ := pc side
  have tail_ : Returns p pol fuel ⟨g.seek.proc,if !same then at_+10 else at_+8,done_⟩ m tag out m := by
    cases same <;> exact rest
  have s7 : g.seek.proc.code[at_+7]? = some (.step (.cmp .eq (.reg 4) (.lit 0)) (at_+10) (at_+8)) := by
    cases side <;> exact g.scan.site _
  have s6 : g.seek.proc.code[at_+6]? = some (.step (.drop 3) (at_+7) (at_+7)) := by cases side <;> exact g.scan.site _
  have s5 : g.seek.proc.code[at_+5]? = some (.step (.drop 2) (at_+6) (at_+6)) := by cases side <;> exact g.scan.site _
  have resumed := ((tail_.before (step s7 test)).before (step s6 right)).before (step s5 left)
  have s4 : g.seek.proc.code[at_+4]? = some (.step (.call g.cmp.name [] [2,3,4] []) (at_+5) (at_+5)) := by
    cases side <;> exact g.scan.site _
  have called := g.cmp.call (s:=seed) s4 rfl c (Nat.le_refl 3) rfl resumed
  have s3 : g.seek.proc.code[at_+3]? = some (.step (.set 4 (.lit 1)) (at_+4) (at_+4)) := by
    cases side <;> exact g.scan.site _
  have s2 : g.seek.proc.code[at_+2]? = some (.step (.borrowCell 2 0 (.reg 5)) (at_+3) (if side then 26 else 24)) := by
    cases side <;> exact g.scan.site _
  have s1 : g.seek.proc.code[at_+1]? = some (.step (.bin .sub 5 (.reg 6) (.lit 1)) (at_+2) (at_+2)) := by
    cases side <;> exact g.scan.site _
  have got := ((called.before (step s3 set_)).before (step s2 earlier)).before (step s1 sub)
  exact (got.before (step (readSite g side) later)).extend (by omega)

theorem matched (j : Nat) :
    Returns p pol 2 ⟨g.seek.proc,pc side+8,entry i j (word 1) (word j.toUInt64)⟩ m true
      (i.reply (some j)) m := by
  let s := entry i j (word 1) (word j.toUInt64)
  have set_ : runOp pol s m (.set 1 (.reg 5)) = .ok ⟨true,s.set! 1 (word j.toUInt64),m⟩ := rfl
  cases side
  · exact ⟨_,(step (g.scan.site 9) set_).trans (ret (g.scan.site 10)),rfl⟩
  · exact ⟨_,(step (g.scan.site 20) set_).trans (ret (g.scan.site 21)),rfl⟩

theorem different (j : Nat)
    (rest : Returns p pol n ⟨g.seek.proc,pc (!side),entry i (j+1) (word 0) (word j.toUInt64)⟩ m tag out m) :
    Returns p pol (n+2) ⟨g.seek.proc,pc side+10,entry i j (word 0) (word j.toUInt64)⟩ m tag out m := by
  let s := entry i j (word 0) (word j.toUInt64)
  let t := entry i (j+1) (word 0) (word j.toUInt64)
  have inc : runOp pol s m (.bin .add 6 (.reg 6) (.lit 1)) = .ok ⟨true,t,m⟩ := by
    unfold t entry
    rw [show (j+1+1).toUInt64 = (j+1).toUInt64+1 from UInt64.ofNat_add (j+1) 1];rfl
  cases side
  · exact (rest.before (step (yes:=12) (no:=12) (g.scan.site 11) inc)).extend (by omega)
  · exact (rest.before (jump (g.scan.site 23))).before (step (g.scan.site 22) inc)

end Prefix

end Vive.Core.Reference.Library.VectorDedup.Natural
