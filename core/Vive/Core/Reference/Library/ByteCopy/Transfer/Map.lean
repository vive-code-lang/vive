-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ByteCopy.Transfer.Model

/-! The byte map reads one byte, sends its word through an
    ordinary identity worker and writes the byte at the same index. -/
namespace Vive.Core.Reference.Library.ByteCopy.Transfer.Bulk
open Machine

def code (wordIdentity : String) : List Instr :=
  [.step (.len 3 0) 1 1,.step (.divmod 7 8 (.reg 3) (.lit 1)) 2 16,
   .step (.cmp .eq (.reg 8) (.lit 0)) 3 16,.step (.len 9 1) 4 4,
   .step (.cmp .le (.reg 3) (.reg 9)) 5 16,
   .step (.set 4 (.lit 0)) 6 6,.step (.set 5 (.lit 0)) 7 7,
   .step (.cmp .lt (.reg 4) (.reg 3)) 8 14,.step (.byteLoad 6 0 (.reg 4) .u8) 9 16,
   .step (.bin .add 4 (.reg 4) (.lit 1)) 10 10,.step (.call wordIdentity [] [6] []) 11 16,
   .step (.byteStore 1 (.reg 5) (.reg 6) .u8) 12 16,.step (.bin .add 5 (.reg 5) (.lit 1)) 13 13,
   .jump 7,.step (.set 2 (.reg 5)) 15 15,.ret true,.ret false]

structure Mapper (p : Checked) (q : CheckedProc) where
  identity : Worker p (fun q => PLift (Body q [.ret true] 0))
  body : Body q (code identity.name) 7

def work (r : Request) (n count residue cap read written sample : Option Value) : Slots :=
  #[Bytes.view r.src,Bytes.view r.dst,none,n,read,written,sample,count,residue,cap]
abbrev length_ (r : Request) := word r.n.toUInt64
def slots (r : Request) (read written sample : Option Value) : Slots :=
  work r (length_ r) (length_ r) (word 0) (word r.size.toUInt64) read written sample
def ready (r : Request) := slots r none none none
def stage (r : Request) (i j : Nat) (a : Option Value) := slots r (word i.toUInt64) (word j.toUInt64) a
abbrev header (r : Request) (i : Nat) (last : Option Value) := stage r i i last

private theorem div_one (rd : readArg s i = .ok n) :
    runOp policy s mem (.divmod j k i (.lit 1)) = .ok ⟨true,(s.set! j (word n)).set! k (word 0),mem⟩ := by
  have one : readArg s (.lit 1) = .ok 1 := rfl
  simp [runOp,rd,one,bind,Except.bind,pure,Except.pure]

theorem Mapper.enter (h : Mapper p q) (r : Request) :
    run p r.policy q r.mem (fuel+5) 0 (entrySlots q (r.args none)) =
      run p r.policy q r.mem fuel (if r.ok then 5 else 16) (ready r) := by
  let shape := fun a b c d => work r a b c d none none none
  let begin_ := shape none none none none
  let measured := shape (length_ r) none none none
  let counted := shape (length_ r) (length_ r) (word 0) none
  let n := r.n.toUInt64
  let s := ready r
  have len : runOp r.policy begin_ r.mem (.len 3 0) = .ok ⟨true,measured,r.mem⟩ := rfl
  have unit : runOp r.policy measured r.mem (.divmod 7 8 (.reg 3) (.lit 1)) =
      .ok ⟨true,counted,r.mem⟩ := by rw [div_one (n:=n) rfl]; rfl
  have zero : runOp r.policy counted r.mem (.cmp .eq (.reg 8) (.lit 0)) = .ok ⟨true,counted,r.mem⟩ := rfl
  have cap : runOp r.policy counted r.mem (.len 9 1) = .ok ⟨true,s,r.mem⟩ := rfl
  have fits : runOp r.policy s r.mem (.cmp .le (.reg 3) (.reg 9)) = .ok ⟨r.ok,s,r.mem⟩ := by
    rw [show r.ok=IR.Cmp.le.eval n r.size.toUInt64 from (cmp_le r.source r.target).symm]; rfl
  rw [entry_vacant_locals h.body.vacant]
  change run _ _ _ _ _ _ begin_ = _
  rw [step (h.body.site 0) len,if_pos rfl,step (h.body.site 1) unit,if_pos rfl,
    step (h.body.site 2) zero,if_pos rfl,step (h.body.site 3) cap,if_pos rfl,
    step (h.body.site 4) fits]
end Vive.Core.Reference.Library.ByteCopy.Transfer.Bulk
