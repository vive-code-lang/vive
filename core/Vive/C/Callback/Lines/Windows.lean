-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Lines.Cursor

/-! Every finite execution of the parsed C loop is the ordered invocation sequence for the lossless partition of the original bytes. The proof treats worker calls as effectful and potentially refusing, and establishes the exact trace before any such stop. -/
namespace Vive.C.Callback.Lines

open Views (Heap Descriptor)
open Core.Reference (ByteView)
open Core.Reference.Library.VisitLines (lf scan windows Window Bytes)

def chain (a : Adapter) (m : Machine Pointer σ) (old : Slot) (marker : UInt64) :
    List ByteView → UInt64 → σ → Bool → Option (Journal Pointer σ)
  | [],total,ctx,flag => finish a old total ctx flag true
  | v::rest,total,ctx,flag =>
    submit a m old marker (flat [input v]) total ctx flag (chain a m old marker rest)

variable {start pos : UInt64}

theorem Reads.chain (ag : Reads heap d v bytes) (a : Adapter) (m : Machine Pointer σ)
    (ord : start ≤ pos) (bound : pos ≤ d.len) (below : bytes.drop pos.toNat = tail)
    (fuel : Nat) (enough : tail.length < fuel) :
    (canonical marker).walk a m heap d old fuel start pos =
      Lines.chain a m old marker ((scan start.toNat pos.toNat tail).map (Window.view v)) := by
  induction tail generalizing start pos fuel with
  | nil =>
    have len := congrArg List.length below
    simp only [List.length_drop,List.length_nil] at len
    have size := ag.size
    have top : pos ≥ d.len := UInt64.le_iff_toNat_le.mpr (by omega)
    cases fuel with
    | zero => omega
    | succ n =>
      funext total ctx flag
      simp [Loop.walk,Loop.pick,top,Lines.chain,scan]
  | cons b tail ih =>
    have hit := ag.inside below
    have step := succ_val hit
    have read : bytes.drop (pos+1).toNat = tail := by
      rw [step,←List.drop_drop,below]
      rfl
    have next_ : pos+1 ≤ d.len := UInt64.le_iff_toNat_le.mpr (by rw [step]; exact UInt64.lt_iff_toNat_lt.mp hit)
    have ordered : start ≤ pos+1 := UInt64.le_iff_toNat_le.mpr (by rw [step]; have := UInt64.le_iff_toNat_le.mp ord; omega)
    cases fuel with
    | zero => omega
    | succ n =>
      have room : tail.length < n := by simp at enough; omega
      have advance := ih (start := pos+1) (UInt64.le_iff_toNat_le.mpr (Nat.le_refl _)) next_ read n room
      have skip_ := ih ordered next_ read n room
      rw [step] at advance skip_
      funext total ctx flag
      simp only [Loop.walk,ag.select ord below,spot,scan]
      by_cases br : b = lf
      · simp only [br,if_true,List.map_cons,Lines.chain,bind,Option.bind]
        exact congrArg _ advance
      by_cases atEnd : tail = []
      · rw [atEnd] at advance ⊢
        simp only [br,if_false,List.isEmpty_nil,↓reduceIte,List.map_cons,List.map_nil,Lines.chain,bind,Option.bind]
        exact congrArg _ advance
      · have more : tail.isEmpty = false := by cases tail <;> simp_all
        simp only [br,if_false,more,Bool.false_eq_true,↓reduceIte,bind,Option.bind]
        exact congrFun (congrFun (congrFun skip_ total) ctx) flag

theorem Reads.initial (ag : Reads heap d v bytes) (a : Adapter) (m : Machine Pointer σ) :
    (canonical marker).walk a m heap d old (d.len.toNat+1) 0 0 0 ctx false =
      Lines.chain a m old marker ((windows bytes).map (Window.view v)) 0 ctx false := by
  rw [ag.chain a m (by decide) (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)) (tail := bytes) rfl _ (by rw [ag.size]; omega)]
  rfl

end Vive.C.Callback.Lines
