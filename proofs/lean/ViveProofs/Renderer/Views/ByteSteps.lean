-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Steps

/-! An actual parsed C branch selects the same byte address and
    continuation as its selected primitive. Distinct descriptors can
    name overlapping ranges of the shared array object. -/
namespace ViveProofs.Renderer.Views
open Vive Vive.Core Reference Native
open C.Views (Vars Block Transfer)
open Library.Bytes.Access (Probe)
variable {vars : Vars} {m : Memory} {s : Slots} {c : C.Views.Slots} {t : Transfer}

private theorem room (bound : Encodes d v) (loaded : C.Views.getView vars c t.view = some d)
    (idx : Workers.WordVal (C.Views.lookup vars c) t.index x) :
    Renderer.Test (C.Views.lookup vars c) t.toOperands.room (x.toNat < v.length) := by
  simpa only [Transfer.Operands.room,UInt64.lt_iff_toNat_lt,bound.length] using
    (asWord idx).lt (asWord (sizeField loaded))

private theorem refused {cond : Option C.Scalar.Expr} (h : Storage vars.length m s c) (failure : t.failure = some (C.label no))
    (fail : C.Views.enabled (C.Views.lookup vars c) cond = some false) :
    Follows (.byte cond t) vars m c yes no ⟨false,s,m⟩ := by
  refine ⟨_,?_,h,Interleaving.Confined.refl⟩
  simp [Block.eval,C.Views.access,fail,failure]

theorem byteSteps (h : Storage vars.length m s c) (source : ViewC.byte vars test t op)
    (success : t.success = C.label yes) (failure : t.failure = some (C.label no))
    (ran : runOp policy s m op = .ok effect) :
    Follows (.byte test t) vars m c yes no effect := by
  unfold ViewC.byte at source
  split at source
  · rename_i dst src index
    split at source <;> try contradiction
    rename_i place action
    obtain ⟨target,ptr,idx,rfl⟩ := source
    obtain ⟨v,readV,rest⟩ := Result.bind_ok ran
    obtain ⟨x,readX,_⟩ := Result.bind_ok rest
    obtain ⟨d,found,_,enc,backed⟩ := h.binding readV ptr
    let p : Probe := ⟨policy,m,v,x,0⟩
    have res := (p.load (dst := dst) readV readX).symm.trans ran
    have expr := h.arg readX idx
    have check := condition (room enc found expr)
    cases res
    by_cases hit : x.toNat < v.length
    · simp only [p,Probe.readable,hit,decide_true,↓reduceIte]
      refine ⟨_,?_,h.updated (word_bound target) .word,Interleaving.Confined.refl⟩
      simp [Block.eval,C.Views.access,C.Views.enabled,check,hit,integer expr,action,found,enc.read (backed.live hit) hit,
        h.target target,success,Probe.prior]
    · simp only [p,Probe.readable,hit,decide_false,Bool.false_eq_true,↓reduceIte]
      exact refused h failure (by simp [C.Views.enabled,check,hit])
  · rename_i dst index val
    split at source <;> try contradiction
    rename_i value action
    obtain ⟨ptr,idx,w,rfl⟩ := source
    obtain ⟨v,readV,rest⟩ := Result.bind_ok ran
    obtain ⟨x,readX,tail⟩ := Result.bind_ok rest
    obtain ⟨y,readY,_⟩ := Result.bind_ok tail
    obtain ⟨d,found,editable,enc,backed⟩ := h.binding readV ptr
    let p : Probe := ⟨policy,m,v,x,y⟩
    have res := (p.store readV readX readY).symm.trans ran
    have expr := h.arg readX idx
    have rhs := h.arg readY w
    have check : C.Views.test (C.Views.lookup vars c) (.andAlso t.toOperands.room (.binary .le value (.literal .int 255))) =
        some p.storable := by
      simpa [p,Probe.storable,ByteAccess.Parsing.small] using
        condition (eval_and (room enc found expr) (asWord rhs).bound)
    cases res
    by_cases hit : p.storable
    · have ok : x.toNat < v.length := (of_decide_eq_true hit).1
      have edit := (p.edited (backed.live ok) hit).confined
      simp only [hit,↓reduceIte]
      refine ⟨_,?_,h.after edit,edit.weaken (fun _ _ _ => True.intro)⟩
      simp [Block.eval,C.Views.access,C.Views.enabled,check,hit,integer expr,integer rhs,action,editable,
        enc.store (backed.live ok) ok,success,Probe.after,p]
    · simp only [Bool.eq_false_iff.mpr hit,Bool.false_eq_true,↓reduceIte]
      exact refused h failure (by simp [C.Views.enabled,check,hit])
  · contradiction

end ViveProofs.Renderer.Views
