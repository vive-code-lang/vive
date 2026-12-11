-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Primitive
import Vive.Core.Reference.Library.VectorDrain.Model

/-! After rotation the unselected prefix and suffix form one contiguous
kept prefix. The drain cursor starts at its length. -/
namespace Vive.Core.Reference.Library.VectorDrain
open Machine
open Rearrange (Input)

def region (x : Input) : Rearrange.Rotate.Range := ⟨x.cap,x.first,x.stop,x.xs.length.toUInt64⟩

theorem region_ok (x : Input) : (region x).ordered x.xs.length ↔ x.valid := by
  simp [region,Rearrange.Rotate.Range.ordered,Input.valid,UInt64.toNat_ofNat_of_lt' x.fits]

theorem rearranged (x : Input) :
    Rearrange.rotated x.xs x.first.toNat x.stop.toNat x.xs.length = outside x ++ selected x := by
  have h : (x.xs.drop x.stop.toNat).take (x.xs.length-x.stop.toNat) = x.xs.drop x.stop.toNat := by
    rw [← List.length_drop,List.take_length]
  simp [Rearrange.rotated,Rearrange.between,outside,selected,h]

theorem lengths (x : Input) (valid : x.valid) : (outside x).length + (selected x).length = x.xs.length := by
  rw [selected,Rearrange.width x.xs valid.2]
  simp only [outside,List.length_append,List.length_take,List.length_drop]
  obtain ⟨_,_⟩ := valid
  omega

def beginCode (name : String) : List Instr :=
  [.step (.len 6 0) 1 1,.step (.call name [] [0,1,2,6] []) 2 8,
   .step (.bin .sub 8 (.reg 2) (.reg 1)) 3 3,.step (.bin .sub 7 (.reg 6) (.reg 8)) 4 4,
   .step (.compactOpen 4 0 (.reg 7)) 5 8,.step (.pack 5 [4]) 6 6,.step (.pack 3 [5]) 7 7,.ret true,.ret false]

structure Begins (p : Checked) (q : CheckedProc) where
  rotate : Worker p (Rearrange.Rotate.Certificate p)
  body : Body q (beginCode rotate.name) 5

def Begins.read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Begins p q) := do
  let rotate ← Worker.find? p q 1 (Rearrange.Rotate.Certificate.read? p)
  let body ← body? q (beginCode rotate.name) 5
  return ⟨rotate,body.down⟩

private def slots (x : Input) (xs : List Value) (n i width : Option Value := none) : Slots :=
  #[some (.buffer x.cap xs.toArray),word x.first,word x.stop,none,none,none,n,i,width]

private def inspected (x : Input) (xs : List Value) := slots x xs (word x.xs.length.toUInt64)
private def sorted (x : Input) := inspected x (outside x ++ selected x)

private def ready (x : Input) := slots x (outside x ++ selected x) (word x.xs.length.toUInt64)
  (word (outside x).length.toUInt64) (word (selected x).length.toUInt64)

private theorem inspect (h : Begins p q) (x : Input) :
    exec p x.policy (n+1) (frame q (begin_ x).args) [] x.mem = run p x.policy q x.mem n 1 (inspected x x.xs) := by
  have measure : runOp x.policy (slots x x.xs) x.mem (.len 6 0) = .ok ⟨true,inspected x x.xs,x.mem⟩ := by
    have len : x.xs.toArray.size = x.xs.length := by simp
    conv => rhs; unfold inspected; rw [← len]
    rfl
  rw [frame,entry_vacant_locals h.body.vacant]
  exact step (h.body.site 0) measure

private theorem passed (x : Input) : ([0,1,2,6].map fun i => (inspected x x.xs)[i]!).toArray = (region x).args x.xs := rfl

private theorem resumed (x : Input) (ys : List Value) :
    restoreArgs (moveArgs (inspected x x.xs) [0,1,2,6]) [0,1,2,6] ((region x).args ys) = inspected x ys := by
  apply Array.toList_inj.mp
  simp [restoreArgs,moveArgs,region,Rearrange.Rotate.Range.args,inspected,slots]

private theorem site (h : Begins p q) : q.code[1]? = some (.step (.call h.rotate.name [] [0,1,2,6] []) 2 8) := h.body.site 1

private theorem transfer (h : Begins p q) (x : Input)
    (callee : Returns p x.policy cost (frame h.rotate.proc ((region x).args x.xs)) x.mem yes ((region x).args ys) x.mem)
    (rest : Returns p x.policy fuel ⟨q,if yes then 2 else 8,inspected x ys⟩ x.mem yes out x.mem) :
    Returns p x.policy (cost+1+fuel+1) (frame q (begin_ x).args) x.mem yes out x.mem := by
  have call : Returns p x.policy (cost+1+fuel) ⟨q,1,inspected x x.xs⟩ x.mem yes out x.mem :=
    h.rotate.call (site h) (passed x) callee (by change 4 ≤ 4; decide) (resumed x ys) rest
  exact call.before (inspect h x)

private theorem place (h : Begins p q) (x : Input) (valid : x.valid) :
    run p x.policy q x.mem (n+2) 2 (sorted x) = run p x.policy q x.mem n 4 (ready x) := by
  let width := (selected x).length
  let keep := (outside x).length
  let ys := slots x (outside x ++ selected x) (word x.xs.length.toUInt64) none (word width.toUInt64)
  have diff : x.stop - x.first = width.toUInt64 := by
    simp only [width,selected,Rearrange.width x.xs valid.2,← word_sub valid.1,UInt64.ofNat_toNat]
  have retained : x.xs.length.toUInt64 - width.toUInt64 = keep.toUInt64 := by
    rw [← lengths x valid]
    simp [keep,width]
  have count : runOp x.policy (sorted x) x.mem (.bin .sub 8 (.reg 2) (.reg 1)) = .ok ⟨true,ys,x.mem⟩ := by
    unfold ys
    rw [← diff]
    rfl
  have split_ : runOp x.policy ys x.mem (.bin .sub 7 (.reg 6) (.reg 8)) = .ok ⟨true,ready x,x.mem⟩ := by
    conv => rhs; unfold ready; rw [← retained]
    rfl
  rw [step (h.body.site 2) count,if_pos rfl,step (h.body.site 3) split_,if_pos rfl]

private theorem wrap (h : Begins p q) (x : Input) (valid : x.valid) :
    Returns p x.policy 6 ⟨q,2,sorted x⟩ x.mem true #[none,word x.first,word x.stop,some (drain x.cap (cursor x))] x.mem := by
  let ys := (outside x ++ selected x).toArray
  let open_ := ((ready x).set! 0 none).set! 4 (some (.compact x.cap (cursor x)))
  let inner := (open_.set! 4 none).set! 5 (some (VectorInto.iterator x.cap (cursor x)))
  let outer := (inner.set! 5 none).set! 3 (some (drain x.cap (cursor x)))
  have opened : runOp x.policy (ready x) x.mem (.compactOpen 4 0 (.reg 7)) = .ok ⟨true,open_,x.mem⟩ := by
    have ok := lengths x valid
    have bound := x.fits
    have fits : (outside x).length < UInt64.size := by omega
    have size : (outside x).length ≤ ys.size := by simp [ys]
    have items : Core.Compaction.startAt ys (outside x).length = cursor x := by simp [Core.Compaction.startAt,cursor,ys]
    rw [compactOpen_at _ _ _ 0 4 x.cap ys (.reg 7) (outside x).length.toUInt64 rfl rfl,
        UInt64.toNat_ofNat_of_lt' fits,if_pos size,items]
  have first : runOp x.policy open_ x.mem (.pack 5 [4]) = .ok ⟨true,inner,x.mem⟩ := rfl
  have last : runOp x.policy inner x.mem (.pack 3 [5]) = .ok ⟨true,outer,x.mem⟩ := rfl
  refine ⟨outer,?_,rfl⟩
  exact (place h x valid).trans ((step (h.body.site 4) opened).trans ((step (h.body.site 5) first).trans
    ((step (h.body.site 6) last).trans (ret (h.body.site 7)))))

def beginSteps (x : Input) :=
  let i := x.first.toNat
  let j := x.stop.toNat
  let n := x.xs.length
  if x.valid then Rearrange.Rotate.labels (j-i) (n-j) + 8 else Rearrange.Rotate.refusal i j n + 3

theorem Begins.counted (h : Begins p q) (x : Input) : (begin_ x).runs p q (beginSteps x) := by
  by_cases ok : x.valid
  · have callee := h.rotate.cert.counted (policy := x.policy) (m := x.mem) x.fits ((region_ok x).mpr ok)
    rw [show (region x).stop.toNat=x.xs.length from UInt64.toNat_ofNat_of_lt' x.fits,
        show (region x).first=x.first from rfl,show (region x).middle=x.stop from rfl,rearranged] at callee
    have all := transfer h x callee (wrap h x ok)
    unfold Adapter.Call.runs begin_
    simp only [decide_eq_true ok,if_pos ok]
    rw [beginSteps,if_pos ok]
    exact all
  · have callee := h.rotate.cert.rejects (policy := x.policy) (m := x.mem) x.fits (mt (region_ok x).mp ok)
    have stop : Returns p x.policy 1 ⟨q,8,inspected x x.xs⟩ x.mem false (begin_ x).args x.mem :=
      ⟨_,ret (h.body.site 8),rfl⟩
    have all := transfer h x callee stop
    unfold Adapter.Call.runs begin_
    simp only [decide_eq_false ok,if_neg ok]
    rw [beginSteps,if_neg ok]
    simpa only [region,UInt64.toNat_ofNat_of_lt' x.fits] using all

theorem Begins.executes (h : Begins p q) (x : Input) : (begin_ x).runs p q (39+6*(x.xs.length-x.first.toNat)) := by
  apply (h.counted x).extend
  unfold beginSteps
  dsimp only
  by_cases good : x.valid
  · rw [if_pos good]
    have le := Rearrange.Rotate.labels_bound (x.stop.toNat-x.first.toNat) (x.xs.length-x.stop.toNat)
    obtain ⟨_,_⟩ := good
    omega
  · rw [if_neg good,Rearrange.Rotate.refusal]
    split <;> first | omega | split <;> omega

def begin? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation begin_ p q) := do
  let cert ← Begins.read? p q
  return ⟨⟨39,6⟩,cert.executes⟩

end Vive.Core.Reference.Library.VectorDrain
