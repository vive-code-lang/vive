-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VectorInto.Model

/-! Both cursors recover their original token on a refusal. An
    exhausted cursor closes onto the retained prefix. -/
namespace Vive.Core.Reference.Library.VectorInto.Exhaust
open Machine

def start (miss : Nat) : List Instr :=
  [.step (.unpack 0 [2]) 1 1,.step (.len 3 2) 2 2,.step (.cmp .eq (.reg 3) (.lit 0)) 3 miss,
   .step (.compactClose 1 2) 4 miss]
def repack (pc : Nat) : Instr := .step (.pack 0 [2]) (pc+1) (pc+1)

def count (r : Request) := word r.value.pending.size.toUInt64
def slots (r : Request) := #[some (iterator r.cap r.value),none,none,none]
def ready (r : Request) (ok : Bool) :=
  if ok then #[none,some (Value.buffer r.cap r.value.kept),none,count r]
  else #[some (iterator r.cap r.value),none,none,count r]

theorem check (h : Body q (start miss ++ tail) n) (restore : q.code[miss]? = some (repack miss))
    (r : Request) (fit : r.value.pending.size < 2^64) :
    run p r.policy q r.mem (fuel+4) 0 (slots r) =
      run p r.policy q r.mem fuel (if r.value.pending.size == 0 then 4 else miss+1)
        (ready r (r.value.pending.size == 0)) := by
  let c := some (Value.compact r.cap r.value)
  let b := #[none,none,c,none]
  let s := #[none,none,c,count r]
  have split_ : runOp r.policy (slots r) r.mem (.unpack 0 [2]) = .ok ⟨true,b,r.mem⟩ := rfl
  have len : runOp r.policy b r.mem (.len 3 2) = .ok ⟨true,s,r.mem⟩ := rfl
  have same : (r.value.pending.size.toUInt64 == 0) = (r.value.pending.size == 0) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,beq_iff_eq,←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' fit]
    rfl
  have test : runOp r.policy s r.mem (.cmp .eq (.reg 3) (.lit 0)) =
      .ok ⟨r.value.pending.size == 0,s,r.mem⟩ := by rw [←same]; rfl
  refine (step (n:=fuel+3) (h.site 0) split_).trans ((step (h.site 1) len).trans ((step (h.site 2) test).trans ?_))
  cases done : r.value.pending.size == 0
  · have pack : runOp r.policy s r.mem (.pack 0 [2]) = .ok ⟨true,ready r false,r.mem⟩ := rfl
    have route := step (n:=fuel) (p:=p) restore pack
    exact route
  · have no : r.value.unread = [] := by simpa using beq_iff_eq.mp done
    have empty : r.value.close = some r.value.kept := by
      simp [Core.Compaction.close,Core.Compaction.finish,Core.Compaction.contents,no]
    have close : runOp r.policy s r.mem (.compactClose 1 2) = .ok ⟨true,ready r true,r.mem⟩ := by
      rw [runOp,show readCompact s 2 = .ok (r.cap,r.value) from rfl]
      simp only [bind,Except.bind,empty]
      rfl
    have route := step (n:=fuel) (p:=p) (h.site 3) close
    exact route

end Vive.Core.Reference.Library.VectorInto.Exhaust
