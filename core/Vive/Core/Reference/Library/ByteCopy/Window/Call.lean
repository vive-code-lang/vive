-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ByteCopy.Window.Model

namespace Vive.Core.Reference.Library.ByteCopy.Window
open Machine

def windows : List CallWindow := [⟨0,.reg 2,.reg 4,1⟩,⟨1,.reg 3,.reg 4,1⟩]
def code (map : String) : List Instr :=
  [.step (.cmp .eq (.reg 4) (.lit 8)) 1 4,
   .step (.byteLoad 5 0 (.reg 2) .u64le) 2 10,.step (.byteStore 1 (.reg 3) (.reg 5) .u64le) 3 10,.ret true,
   .step (.cmp .eq (.reg 4) (.lit 4)) 5 8,
   .step (.byteLoad 6 0 (.reg 2) .u32le) 6 10,.step (.byteStore 1 (.reg 3) (.reg 6) .u32le) 7 10,.ret true,
   .step (.call map [] [0,1,7] windows) 9 10,.ret true,.ret false]

structure Copies (p : Checked) (q : CheckedProc) where
  map : Worker p (Transfer.Bulk.Mapper p)
  body : Body q (code map.name) 3

def slots (r : Request) (out : Option Value := none) := r.args ++ #[none,none,out]
def parents (r : Request) := [(1,r.dst),(0,r.src)]
def actual (r : Request) : Slots := #[Bytes.view r.input,Bytes.view r.output,none]
private def gather (r : Request) (left right : Option ByteView) :
    Result (Option (Slots × List (Nat × ByteView))) := do
  let some x := left | return none
  let some y := right | return none
  return some (#[Bytes.view x,Bytes.view y,none],parents r)

private theorem prepare (r : Request) :
    prepareCall (slots r) [0,1,7] windows =
      .ok (if r.ok then some (actual r,parents r) else none) := by
  change gather r (r.src.window r.read.toNat r.width) (r.dst.window r.write.toNat r.width) = _
  rw [window,window]
  by_cases rd : r.read.toNat+r.width ≤ r.src.length <;>
    by_cases wr : r.write.toNat+r.width ≤ r.dst.length <;>
    simp [gather,rd,wr,pure,Except.pure,Request.ok,actual,Request.input,Request.output]

private theorem restore (r : Request) (pref : Prefix #[Bytes.view r.input,Bytes.view r.output,out] full) :
    restoreArgs (moveArgs (slots r) [0,1,7]) [0,1,7] (restoreParents (parents r) full) = slots r out := by
  have restored : Prefix #[Bytes.view r.src,Bytes.view r.dst,out] (restoreParents (parents r) full) :=
    (pref.set 1 (Bytes.view r.dst)).set 0 (Bytes.view r.src)
  rw [Range.restore_moved,restored.restore (args:=[0,1,7]) (Nat.le_refl 3)]
  rfl

theorem Copies.bulk (h : Copies p q) (r : Request) :
    Returns p r.policy (10+8*r.spec.units+2) ⟨q,8,slots r⟩ r.mem r.spec.ok r.spec.out r.spec.final := by
  have site : q.code[8]? = some (.step (.call h.map.name [] [0,1,7] windows) 9 10) := h.body.site 8
  have prep := prepare r
  by_cases fit : r.ok
  · let t := r.paired fit
    have yes := r.pair_ok fit
    have worked := h.map.cert.executes t
    simp only [Adapter.Call.runs,Transfer.Request.spec,show t.ok from yes,↓reduceIte] at worked
    simp only [fit,Request.spec,↓reduceIte] at prep ⊢
    have rest : Returns p r.policy 1 ⟨q,9,slots r (word r.width.toUInt64)⟩ r.copied true r.args r.copied :=
      ⟨_,ret (h.body.site 9),rfl⟩
    exact invoke site prep h.map.found h.map.ordinary worked (fun _ full => restore r full) rest
  · simp only [Bool.eq_false_iff.mpr fit,Request.spec,Bool.false_eq_true,↓reduceIte] at prep ⊢
    have failed : run p r.policy q r.mem 2 8 (slots r) = run p r.policy q r.mem 1 10 (slots r) := by
      unfold run; rw [exec]
      simp [advance,site,prep,bind,Except.bind,pure,Except.pure]
    have result : Returns p r.policy 2 ⟨q,8,slots r⟩ r.mem false r.args r.mem :=
      ⟨_,failed.trans (ret (h.body.site 10)),rfl⟩
    exact result.extend (by omega)

end Vive.Core.Reference.Library.ByteCopy.Window
