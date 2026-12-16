-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Cells.Code
import Vive.Core.Reference.ObjectCodec.Observed

/-! Selection by the written position in the enclosing value.
    For a typed view, the whole element must be representable. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Cells
open Core Reference
open FrameOccupancy
open FrameOccupancy.Composition (resident)

def Selects (how : Method) (m : Memory) (parent : Reference.Value) (i : Nat) (item : Reference.Value) : Prop :=
  match how with
  | .resident _ => resident parent i = some item
  | .descriptor => ∃ xs lo hi, parent = Reference.Value.slice xs lo hi ∧ lo+i < hi ∧ xs[lo+i]? = some item
  | .view s => ∃ v, parent = Reference.Value.byteView v ∧ ObjectCodec.ValueAt s m v i item

variable {m : Memory} {slots : Slots} {item parent : Reference.Value} {i : Nat} {l : Layout}

theorem Selects.unique {how : Method} (a : Selects how m parent i x) (b : Selects how m parent i y) : x = y := by
  cases how with
  | resident => exact Option.some.inj (Eq.trans (Eq.symm a) b)
  | descriptor =>
    obtain ⟨_,_,_,rfl,_,eq⟩ := a
    obtain ⟨_,_,_,same,_,other⟩ := b
    cases same
    exact Option.some.inj (eq.symm.trans other)
  | view =>
    obtain ⟨v,rfl,_,old⟩ := a
    obtain ⟨_,same,_,val⟩ := b
    cases same
    exact Option.some.inj (old.decoded.symm.trans val.decoded)

def granted (how : Method) (l : Layout) (slots : Slots) (v : Reference.Value) := match how with
  | .resident loan => slots.set! loan (some (.reference v))
  | _ => slots.set! l.dst (some v)

def published (how : Method) (l : Layout) (slots : Slots) (v : Reference.Value) (ended : List Nat) := match how with
  | .resident _ => (moveArgs (granted how l slots v) ended).set! l.dst (some v)
  | _ => granted how l slots v

def Found (how : Method) (m : Memory) (root : Reference.Value) (i : Nat) := ∃ v, Selects how m root i v

def Reads (how : Method) (l : Layout) (m : Memory) (root : Reference.Value) (i : Nat) (slots : Slots) (out : Reference.Effect) :=
  (∃ v, Selects how m root i v ∧ out = ⟨true,granted how l slots v,m⟩) ∨
  (¬Found how m root i ∧ out = ⟨false,slots,m⟩)

private theorem held {s : Slots} (h : readByteView s src = .ok v) : liveAt s src = .ok (.byteView v) := by
  obtain ⟨_,get,h⟩ := Result.bind_ok h
  split at h <;> cases h
  exact get

theorem borrowed (ran : runOp policy slots m (.borrowCell d src arg) = .ok out) :
    ∃ root n, liveAt slots src = .ok root ∧ readArg slots arg = .ok n ∧
      ((∃ v, resident root n.toNat = some v ∧ out = ⟨true,slots.set! d (some (.reference v)),m⟩) ∨
        ((¬∃ v, resident root n.toNat = some v) ∧ out = ⟨false,slots,m⟩)) := by
  obtain ⟨n,pos,h⟩ := Result.bind_ok ran
  obtain ⟨r,src,h⟩ := Result.bind_ok h
  have select : (match resident r n.toNat with
      | some v => Reference.Effect.mk true (slots.set! d (some (.reference v))) m
      | _ => ⟨false,slots,m⟩) = out := by
    dsimp only at h
    split at h <;> try contradiction
    all_goals simp only [resident,bind,Except.bind,pure,Except.pure] at h ⊢
    all_goals split <;> simp_all only [Except.ok.injEq]
  refine ⟨r,n,src,pos,?_⟩
  cases at_ : resident r n.toNat with
  | some v => rw [at_] at select; exact .inl ⟨v,rfl,select.symm⟩
  | none => rw [at_] at select; exact .inr ⟨by simp,select.symm⟩

private theorem descriptor (ok : Composition.HostOperands rs row (.get l.dst l.src arg))
    (state : Composition.Matches rs args row slots) (ran : runOp policy slots m (.host (.get l.dst l.src arg)) = .ok out) :
    ∃ root n, liveAt slots l.src = .ok root ∧ readArg slots arg = .ok n ∧ Reads .descriptor l m root n.toNat slots out := by
  obtain ⟨kind,pos⟩ := ok
  split at kind <;> try contradiction
  obtain ⟨_,read,shape⟩ := state.operand (.inr (by assumption))
  obtain ⟨n,index⟩ := state.word pos
  cases shape with
  | @slice cells _ first stop _ bounds =>
    refine ⟨_,_,read,index,?_⟩
    by_cases large : first+n.toNat ≥ stop
    · simp [runOp,hostOp,hostResult,read,index,large,bind,Except.bind,pure,Except.pure] at ran
      exact .inr ⟨by simp [Found,Selects,Nat.not_lt.mpr large],ran.symm⟩
    · have inside : first+n.toNat < cells.size := by omega
      simp [runOp,hostOp,hostResult,read,index,large,bind,Except.bind,pure,Except.pure] at ran
      refine .inl ⟨cells[first+n.toNat]!,⟨_,_,_,rfl,by omega,by rw [getElem!_pos cells _ inside]; exact Array.getElem?_eq_getElem inside⟩,?_⟩
      exact ran.symm

theorem Method.observe {how : Method} {g : Checked} {q : CheckedProc} (site : q.code[pc]? = some (.step (how.start l arg) y n))
    (here : ObjectCodec.Current g ⟨q,pc,slots⟩ m)
    (state : Composition.Matches g.records args row slots) (ready : Composition.Ready g.records row (how.start l arg)) :
    ∃ root index out, liveAt slots l.src = .ok root ∧ readArg slots arg = .ok index ∧
      runOp policy slots m (how.start l arg) = .ok out ∧ Reads how l m root index.toNat slots out := by
  obtain ⟨out,ran⟩ := state.runs (mem:=m) (policy:=policy) ready
  suffices ∃ root i, liveAt slots l.src = .ok root ∧ readArg slots arg = .ok i ∧ Reads how l m root i.toNat slots out by
    obtain ⟨r,i,src,pos,h⟩ := this
    exact ⟨r,i,out,src,pos,ran,h⟩
  cases how with
  | resident => exact borrowed ran
  | descriptor => exact Cells.descriptor ready state ran
  | view shape =>
    obtain ⟨v,i,src,pos,res⟩ := here.observedRead site ran
    refine ⟨_,i,held src,pos,?_⟩
    rcases res with ⟨x,found,done⟩|⟨empty,done⟩
    · exact .inl ⟨x,⟨v,rfl,found⟩,done⟩
    · exact .inr ⟨by simpa [Found,Selects] using empty,done⟩

end Vive.Compiler.Correspondence.Framed.Indexed.Cells
