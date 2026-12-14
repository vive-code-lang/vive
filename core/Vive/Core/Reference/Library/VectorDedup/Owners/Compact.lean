-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VectorDedup.Owners.Scan
import Vive.Core.Reference.Library.VectorDedup.Recovery

namespace Vive.Core.Reference.Library.VectorDedup.Owners
open OwnerKey (Key)
open Machine

def code (scan eq_ finish : String) : List Instr :=
  [.step (.borrow 6 0 {}) 1 1, .step (.call scan [] [6,5] []) 2 26, .step (.drop 6) 3 3,
   .step (.compactOpen 1 0 (.reg 5)) 4 25, .step (.compactNext 1 2) 5 20,
   .step (.borrow 7 2 {}) 6 6, .step (.compactNext 1 3) 7 18, .step (.borrow 8 3 {}) 8 8,
   .step (.set 4 (.lit 1)) 9 9, .step (.call eq_ [] [7,8,4] []) 10 10,
   .step (.drop 8) 11 11, .step (.cmp .eq (.reg 4) (.lit 0)) 14 12, .step (.drop 3) 13 13,
   .jump 6, .step (.drop 7) 15 15, .step (.compactKeep 1 2) 16 22, .step (.move 3 2) 17 17,
   .jump 5, .step (.drop 7) 19 19, .step (.compactKeep 1 2) 20 23,
   .step (.call finish [] [1,0] []) 21 21, .ret true, .step (.drop 3) 23 23,
   .step (.drop 2) 24 24, .step (.call finish [] [1,0] []) 25 25, .ret false,
   .step (.drop 6) 27 27, .ret true]

structure Certificate (p : Checked) (q : CheckedProc) where
  scan : Worker p (Scan.Certificate p)
  close : FinishWorker p
  body : Body q (code scan.name scan.cert.cmp.name close.name) 8

namespace Compact

def window (ks : List Key) (gaps : Nat) (x : Key) (ys : List Key) : Window :=
  ⟨residents ks,gaps,x.owner,ys.map Key.owner⟩

def live (cap cut : Nat) (w : Window) (flag : Option Value) : Slots :=
  #[none,some (.compact cap (w.cursor 1)),some w.earlier,none,flag,word cut.toUInt64,
    none,some (.reference w.earlier),none]

private def pair (cap cut : Nat) (w : Window) (y : Key) (flag : Option Value) : Slots :=
  #[none,some (.compact cap (w.cursor 2)),some w.earlier,some y.owner,flag,word cut.toUInt64,
    none,some (.reference w.earlier),none]

def vector (cap : Nat) (ks : List Key) : Slots := #[some (.buffer cap (residents ks))]

private theorem finish (h : Certificate p q) (ks : List Key) (x : Key) (flag : Option Value) :
    Returns p policy 7 ⟨q,6,live cap cut (window ks gaps x []) flag⟩ m true
      (vector cap (ks++[x])) m := by
  let w := window ks gaps x []
  let f := live cap cut w flag
  let a := f.set! 7 none
  let b : Slots := #[none,some (.compact cap w.restored),none,none,flag,word cut.toUInt64,none,none,none]
  let c : Slots := #[some (.buffer cap (residents (ks++[x]))),none,none,none,flag,word cut.toUInt64,none,none,none]
  have stop : runOp policy f m (.compactNext 1 3) = .ok ⟨false,f,m⟩ := rfl
  have free : runOp policy f m (.drop 7) = .ok ⟨true,a,m⟩ := Scan.drop_view (v:=x.owner) rfl
  have keep : runOp policy a m (.compactKeep 1 2) = .ok ⟨true,b,m⟩ := rfl
  have done_ := FinishWorker.recovers (m:=m) (policy:=policy) h.close cap w.restored
  have cost : Core.Compaction.Finish.cost w.restored = 2 := if_pos (Or.inr rfl)
  have full : w.restored.finish = residents (ks++[x]) := by
    rw [Window.finish];simp [w,Window.contents,window,residents]
  rw [cost,full] at done_
  have end_ : Returns p policy 1 ⟨q,21,c⟩ m true (vector cap (ks++[x])) m :=
    ⟨c,ret (h.body.site 21),rfl⟩
  have restore := h.close.call (s:=b) (h.body.site 20) rfl done_ (by change 2≤3;decide) rfl end_
  exact ((restore.before (step (h.body.site 19) keep)).before
    (step (h.body.site 18) free)).before (step (h.body.site 6) stop)

private theorem skip (h : Certificate p q) (w : Window) (y : Key)
    (rest : Returns p policy n ⟨q,6,live cap cut w.skip (word 1)⟩
      (Reference.release y.owner m) true out final) :
    Returns p policy (n+2) ⟨q,12,pair cap cut w y (word 1)⟩ m true out final := by
  have free : runOp policy (pair cap cut w y (word 1)) m (.drop 3) =
      .ok ⟨true,live cap cut w.skip (word 1),Reference.release y.owner m⟩ := rfl
  exact (rest.before (jump (h.body.site 13))).before (step (h.body.site 12) free)

private theorem keep (h : Certificate p q) (w : Window) (y : Key)
    (rest : Returns p policy n ⟨q,6,live cap cut (w.keep y.owner) (word 0)⟩ m true out final) :
    Returns p policy (n+5) ⟨q,14,pair cap cut w y (word 0)⟩ m true out final := by
  let t := w.keep y.owner
  let f := pair cap cut w y (word 0)
  let a := f.set! 7 none
  let b : Slots := #[none,some (.compact cap (t.cursor 1)),none,some y.owner,word 0,word cut.toUInt64,none,none,none]
  let c := (live cap cut t (word 0)).set! 7 none
  have free : runOp policy f m (.drop 7) = .ok ⟨true,a,m⟩ := Scan.drop_view (v:=w.earlier) rfl
  have put : runOp policy a m (.compactKeep 1 2) = .ok ⟨true,b,m⟩ := rfl
  have move : runOp policy b m (.move 3 2) = .ok ⟨true,c,m⟩ := rfl
  have lend : runOp policy c m (.borrow 7 2 {}) = .ok ⟨true,live cap cut t (word 0),m⟩ := rfl
  have cycle := (rest.before (step (h.body.site 5) lend)).before (jump (h.body.site 17))
  exact ((cycle.before (step (h.body.site 16) move)).before
    (step (h.body.site 15) put)).before (step (h.body.site 14) free)

private theorem test (h : Certificate p q) (ks : List Key) (x y : Key)
    (ys : List Key) (flag : Option Value)
    (rest : Returns p policy n ⟨q,if x.same y then 12 else 14,
      pair cap cut (window ks gaps x ys) y (word (if x.same y then 1 else 0))⟩
      m true out final) :
    Returns p policy (6*y.cells.size+13+n)
      ⟨q,6,live cap cut (window ks gaps x (y::ys)) flag⟩ m true out final := by
  let w := window ks gaps x ys
  let val := if x.same y then (1:UInt64) else 0
  let f := live cap cut (window ks gaps x (y::ys)) flag
  let t := pair cap cut w y flag
  let a := t.set! 8 (some y.view)
  let b := (pair cap cut w y (word 1)).set! 8 (some y.view)
  let c := (pair cap cut w y (word val)).set! 8 (some y.view)
  let d := pair cap cut w y (word val)
  have read : runOp policy f m (.compactNext 1 3) = .ok ⟨true,t,m⟩ := rfl
  have lend : runOp policy t m (.borrow 8 3 {}) = .ok ⟨true,a,m⟩ := rfl
  have put : runOp policy a m (.set 4 (.lit 1)) = .ok ⟨true,b,m⟩ := rfl
  have free : runOp policy c m (.drop 8) = .ok ⟨true,d,m⟩ := Scan.drop_view (v:=y.owner) rfl
  have compare_ : runOp policy d m (.cmp .eq (.reg 4) (.lit 0)) = .ok ⟨!(x.same y),d,m⟩ := by
    unfold d val;cases x.same y <;> rfl
  have resumed := step (p:=p) (n:=n) (h.body.site 11) compare_
  have pc : (if !(x.same y) then 14 else 12) = if x.same y then 12 else 14 := by
    cases x.same y <;> rfl
  rw [pc] at resumed
  have after := (rest.before resumed).before (step (h.body.site 10) free)
  let eq_ := h.scan.cert.cmp
  have worker := eq_.cert.down.compares (p:=p) (policy:=policy) (m:=m) x y 1
  have call_ := eq_.call (s:=b) (h.body.site 9) rfl worker (by exact Nat.le_refl 3) rfl after
  have run_ := ((call_.before (step (h.body.site 8) put)).before
    (step (h.body.site 7) lend)).before (step (h.body.site 6) read)
  exact run_.extend (by omega)

private theorem save (ks : List Key) (x y : Key) (ys : List Key) :
    (window ks gaps x ys).keep y.owner = window (ks++[x]) gaps y ys := by
  have e : residents (ks++[x]) = (residents ks).push x.owner := by
    apply Array.toList_inj.mp
    simp [residents]
  simp only [window,Window.keep,e]

/-- Carry the first resident of a run, preserving its identity when
    an equal candidate is released. The prefix before this run stays put. -/
theorem loop (h : Certificate p q) (ks : List Key) (gaps : Nat) (x : Key) (ys : List Key)
    (flag : Option Value) (m : Memory) :
    Returns p policy (18*size ys+7)
      ⟨q,6,live cap cut (window ks gaps x ys) flag⟩ m true
      (vector cap (ks ++ (fold x ys).kept)) (settle m (fold x ys).released) := by
  induction ys generalizing ks gaps x flag m with
  | nil => exact finish h ks x flag
  | cons y ys ih =>
    have route : Returns p policy (18*size ys+12)
        ⟨q,if x.same y then 12 else 14,
          pair cap cut (window ks gaps x ys) y (word (if x.same y then 1 else 0))⟩ m true
        (vector cap (ks ++ (fold x (y::ys)).kept)) (settle m (fold x (y::ys)).released) := by
      by_cases e : x.same y
      · simp only [fold,e,↓reduceIte]
        have next_ := ih ks (gaps+1) x (word 1) (Reference.release y.owner m)
        exact (skip h (window ks gaps x ys) y next_).extend (by omega)
      · simp only [fold,e,↓reduceIte,Result.prepend]
        have next_ := ih (ks++[x]) gaps y (word 0) m
        rw [←save ks x y ys,List.append_assoc] at next_
        exact keep h (window ks gaps x ys) y next_
    exact (test h ks x y ys flag route).extend (by simp only [size,List.map_cons,List.sum_cons];omega)

end Compact
end Vive.Core.Reference.Library.VectorDedup.Owners
