-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Slices.View

namespace ViveProofs.Libraries.Slices

open Vive.Core Reference Library IndexedSort

variable {v : View} {s : Bank}

theorem lengthFrom (site : q.code[pc]? = some (.step (.len dst src) y z))
    (origin : v.Origin raw) (input : liveAt (packed n s) src = .ok raw)
    (rest : At p pol q n y m (s.set dst (reg v.n)) P) : At p pol q n pc m s P := by
  refine At.write site dst _ ?_ rest
  have size : v.first+v.n-v.first = v.n := by omega
  cases origin <;>
    simp [runOp,readLength,input,View.value,View.range,View.array,size,bind,pure,Except.bind,Except.pure,Keys.packed_set,-Array.set!_eq_setIfInBounds]

theorem length (site : q.code[pc]? = some (.step (.len dst src) y z))
    (input : liveAt (packed n s) src = .ok v.value)
    (rest : At p pol q n y m (s.set dst (reg v.n)) P) : At p pol q n pc m s P := lengthFrom site .current input rest

theorem lookup (site : q.code[pc]? = some (.step (.borrowCell dst src index) y z)) (bounded : i < UInt64.size)
    (input : liveAt (packed n s) src = .ok v.value) (value : readArg (packed n s) index = .ok i.toUInt64)
    (found : i < v.n → At p pol q n y m (s.set dst (ref (v.read i))) P)
    (miss : v.n ≤ i → At p pol q n z m s P) : At p pol q n pc m s P := by
  have get := v.get i
  unfold View.elements at get
  by_cases inside : i < v.n
  · refine At.advance site (ok := true) ?_ (found inside)
    simp [runOp,input,value,UInt64.toNat_ofNat_of_lt' bounded,View.value,View.range,get,inside,ref,bind,pure,
      Except.bind,Except.pure,Keys.packed_set,-Array.set!_eq_setIfInBounds]
  · refine At.advance site (ok := false) ?_ (miss (by omega))
    simp [runOp,input,value,UInt64.toNat_ofNat_of_lt' bounded,View.value,View.range,get,inside,bind,pure,Except.bind,Except.pure]

theorem fetch (site : q.code[pc]? = some (.step (.borrowCell dst src index) y z)) (bounded : i < v.n)
    (input : liveAt (packed n s) src = .ok v.value) (value : readArg (packed n s) index = .ok i.toUInt64)
    (rest : At p pol q n y m (s.set dst (ref (v.read i))) P) : At p pol q n pc m s P :=
  lookup site (Nat.lt_trans bounded v.sized) input value (fun _ => rest) (by omega)

private def changeSlot (m : Memory) (slots : Slots) (dst : Nat) : Option Value → Effect
  | some item => ⟨true,slots.set! dst (some item),m⟩
  | none => ⟨false,slots,m⟩

private theorem effect (origin : v.Origin raw) (input : liveAt slots src = .ok raw)
    (a : readArg slots start = .ok i) (b : readArg slots count = .ok k) :
    runOp pol slots m (.openSlice dst src start count) = .ok (changeSlot m slots dst (v.range? i.toNat k.toNat)) := by
  rw [←v.project]
  cases eq : Span.project v.elements i.toNat k.toNat <;> cases origin <;>
    simp only [View.elements,View.array,Nat.zero_add] at eq <;>
    simp [runOp,bind,pure,Except.bind,Except.pure,input,View.value,View.range,a,b,eq,changeSlot]

theorem projectFrom (site : q.code[pc]? = some (.step (.openSlice dst src start count) y z))
    (hi : i < UInt64.size) (hn : k < UInt64.size) (origin : v.Origin raw) (input : liveAt (packed n s) src = .ok raw)
    (a : readArg (packed n s) start = .ok i.toUInt64) (b : readArg (packed n s) count = .ok k.toUInt64)
    (pass : i+k ≤ v.n → At p pol q n y m (s.set dst (some (v.range i k))) P)
    (fail : v.n < i+k → At p pol q n z m s P) : At p pol q n pc m s P := by
  have op := effect (pol := pol) (m := m) (dst := dst) origin input a b
  simp only [UInt64.toNat_ofNat_of_lt' hi,UInt64.toNat_ofNat_of_lt' hn,View.range?] at op
  by_cases bound : i+k ≤ v.n
  · rw [if_pos bound] at op
    refine At.advance site (ok := true) ?_ (pass bound)
    simpa only [changeSlot,Keys.packed_set] using op
  · rw [if_neg bound] at op
    exact At.advance site (ok := false) op (fail (by omega))

theorem project (site : q.code[pc]? = some (.step (.openSlice dst src start count) y z))
    (hi : i < UInt64.size) (hn : k < UInt64.size) (input : liveAt (packed n s) src = .ok v.value)
    (a : readArg (packed n s) start = .ok i.toUInt64) (b : readArg (packed n s) count = .ok k.toUInt64)
    (pass : i+k ≤ v.n → At p pol q n y m (s.set dst (some (v.range i k))) P)
    (fail : v.n < i+k → At p pol q n z m s P) : At p pol q n pc m s P :=
  projectFrom site hi hn .current input a b pass fail

theorem interval (site : q.code[pc]? = some (.step (.openSlice dst src start count) y z))
    (ok : i+k ≤ v.n) (input : liveAt (packed n s) src = .ok v.value)
    (a : readArg (packed n s) start = .ok i.toUInt64) (b : readArg (packed n s) count = .ok k.toUInt64)
    (rest : At p pol q n y m (s.set dst (some (v.range i k))) P) : At p pol q n pc m s P :=
  project site (by have := v.sized; omega) (by have := v.sized; omega) input a b (fun _ => rest) (by omega)

end ViveProofs.Libraries.Slices
