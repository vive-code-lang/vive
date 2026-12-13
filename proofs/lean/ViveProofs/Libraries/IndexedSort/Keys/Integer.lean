-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.SignedWord
import ViveProofs.Libraries.IndexedSort.Keys.Order

namespace ViveProofs.Libraries.IndexedSort

open Vive.Core Reference Library
open ViveProofs.Objects.Window (Loaded)
open Vive.Compiler.Correspondence

namespace Keys.Integer

def convert (r : IntRep) : IntOp := ⟨.bits,r,.word⟩
def bits (r : IntRep) (x : Value) := intWord (r.decode (value x))
def biased (r : IntRep) (x : Value) := if r.signed then SignedWord.bias (bits r x) else bits r x

private theorem intWord_decode (x : UInt64) : intWord (IntDomain.word.rep.decode x) = x := by
  apply UInt64.toNat_inj.mp
  have bound := x.toNat_lt
  rw [Arithmetic.encode_nat]
  simp [IntDomain.word,IntDomain.full,IntRep.decode,IntRep.lower,IntRep.bits,IR.WordWidth.bits]
  omega

theorem eval (r : IntRep) (x : Value) : (convert r).eval (value x) 0 = some (bits r x) := by
  unfold IntOp.eval convert
  change some (intWord (IntDomain.word.rep.decode (bits r x))) = _
  rw [intWord_decode]

inductive Plain : Value → Prop
  | word (n) : Plain (.word n)
  | octet (n) : Plain (.octet n)

theorem loaded (h : Loaded (.scalar (.integer d)) x) : Plain x := by
  obtain ⟨bs,off,h⟩ := h
  rw [Objects.Scalar.read] at h
  let z := d.storage.rep.decode (Objects.Scalar.gather (Objects.Scalar.width (.integer d)) bs off)
  change (guard (d.storage.contains z) : Option Unit).bind (fun _ => some (integerValue d.storage (intWord z))) = _ at h
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some.mp h
  cases eq
  unfold integerValue
  split <;> constructor

theorem Plain.read (h : Plain v) (slot : liveAt s i = .ok v) : readInteger s (.reg i) = .ok (value v) := by
  cases h <;> simp [readInteger,slot,bind,pure,Except.bind,Except.pure,value,Objects.Scalar.raw]

private theorem fits (r : IntRep) (x : UInt64) :
    if r.signed then SignedWord.fits (r.decode x) else 0 ≤ r.decode x ∧ r.decode x < 2^64 := by
  have range : Arithmetic.InRange r (r.decode x) := by rw [Arithmetic.decode_eq]; exact Arithmetic.represent_range _ _
  obtain ⟨signed,width⟩ := r
  cases signed <;> cases width <;>
    simp [Arithmetic.InRange,IntRep.lower,IntRep.upper,IntRep.bits,IR.WordWidth.bits,SignedWord.fits] at * <;> omega

private theorem transport (h : SignedWord.fits z) : SignedWord.integer (intWord z) = z := by
  unfold SignedWord.integer
  rw [BitVec.toInt_eq_toNat_cond]
  change (if 2*(intWord z).toNat < 2^64 then ((intWord z).toNat : Int) else ((intWord z).toNat : Int)-2^64) = z
  rw [Arithmetic.encode_nat]
  unfold SignedWord.fits at h
  split <;> omega

theorem biased_value (r : IntRep) (x : Value) :
    ((biased r x).toNat : Int) = r.decode (value x) + if r.signed then 2^63 else 0 := by
  have fit := fits r (value x)
  unfold biased bits
  cases sign : r.signed <;> simp only [sign,Bool.false_eq_true,if_false,if_true] at *
  · rw [Arithmetic.encode_nat]
    omega
  · rw [SignedWord.bias_value,transport fit]

theorem order (r : IntRep) (x y : Value) : biased r x ≤ biased r y ↔ (integerOrder r).le x y := by
  have a := biased_value r x
  have b := biased_value r y
  change _ ↔ r.decode (value x) ≤ r.decode (value y)
  rw [UInt64.le_iff_toNat_le]
  omega

end Keys.Integer

namespace Keys.Integer

def code (r : IntRep) : List Instr :=
  let load i next : Instr := .step (.scalar 3 (.project i ⟨true,[]⟩)) next next
  let cvt i next : Instr := .step (.scalar i (.integer (convert r) (.reg 3) (.lit 0))) next next
  let flip i next : Instr := .step (.bin .xor i (.reg i) (.lit SignedWord.sign)) next next
  let order next : Instr := .step (.bin .order 2 (.reg 4) (.reg 5)) next next
  if r.signed then [load 0 1,cvt 4 2,flip 4 3,load 1 4,cvt 5 5,flip 5 6,order 7,.ret true]
  else [load 0 1,cvt 4 2,load 1 3,cvt 5 4,order 5,.ret true]

variable {s : Bank}

private theorem project (site : q.code[pc]? = some (.step op yes no)) (x : Value)
    (read : runOp pol (packed n s) m op = .ok ⟨true,packed n (s.set 3 (some x)),m⟩)
    (next : At p pol q n yes m (s.set 3 (some x)) P) : At p pol q n pc m s P := At.advance site read next

theorem readBits (site : q.code[pc]? = some (.step (.scalar i (.integer (convert r) (.reg src) (.lit 0))) yes no))
    (x : Value) (ok : Plain x) (live : liveAt (packed n s) src = .ok x)
    (update : (packed n s).set! i (word (bits r x)) = packed n (s.put i (bits r x)))
    (next : At p pol q n yes m (s.put i (bits r x)) P) : At p pol q n pc m s P := by
  refine At.write site i (bits r x) ?_ next
  have int : integerValue (convert r).dst (bits r x) = .word (bits r x) := rfl
  simp [runOp,scalarResult,ok.read live,show readInteger (packed n s) (.lit 0) = .ok 0 from rfl,eval,int,
    bind,pure,Except.bind,Except.pure,update,-Array.set!_eq_setIfInBounds]

theorem compare (body : Body q (code r) 3) (left : Plain x) (right : Plain y) :
    let tag := Words.rank (biased r x) (biased r y)
    ∃ fuel, Returns p pol fuel (Machine.frame q (pair x y 1)) m true (pair x y tag) m := by
  let tag := Words.rank (biased r x) (biased r y)
  suffices h : Produces p pol (Machine.frame q (pair x y 1)) m
      (fun ok out t => ok = true ∧ out = pair x y tag ∧ t = m) by
    obtain ⟨fuel,_,_,_,run_,rfl,rfl,rfl⟩ := h
    exact ⟨fuel,run_⟩
  refine Produces.start body (n := 6) (s := Words.bank x y 1) ?_ rfl
  cases h : r.signed <;> simp only [code,h,Bool.false_eq_true,↓reduceIte] at body
  · have no : tag = Words.rank (bits r x) (bits r y) := by simp [tag,biased,h]
    rw [no]
    refine project (body.site 0) x rfl ?_
    refine readBits (body.site 1) x left rfl rfl ?_
    refine project (body.site 2) y rfl ?_
    refine readBits (body.site 3) y right rfl rfl ?_
    refine At.write (body.site 4) 2 (Words.rank (bits r x) (bits r y)) rfl ?_
    exact At.finish (body.site 5) (pair x y _) rfl ⟨rfl,rfl,rfl⟩
  · have both : tag = Words.rank (SignedWord.bias (bits r x)) (SignedWord.bias (bits r y)) := by simp [tag,biased,h]
    rw [both]
    refine project (body.site 0) x rfl ?_
    refine readBits (body.site 1) x left rfl rfl ?_
    refine At.write (body.site 2) 4 (SignedWord.bias (bits r x)) rfl ?_
    refine project (body.site 3) y rfl ?_
    refine readBits (body.site 4) y right rfl rfl ?_
    refine At.write (body.site 5) 5 (SignedWord.bias (bits r y)) rfl ?_
    refine At.write (body.site 6) 2 (Words.rank (SignedWord.bias (bits r x)) (SignedWord.bias (bits r y))) rfl ?_
    exact At.finish (body.site 7) (pair x y _) rfl ⟨rfl,rfl,rfl⟩

theorem means {d : IntType} (body : Body q (code d.storage.rep) 3) : Means p q (.scalar (.integer d)) (integerOrder d.storage.rep) := by
  intro pol m x y left right
  obtain ⟨fuel,run_⟩ := compare (p := p) (pol := pol) (m := m) body (loaded left) (loaded right)
  exact ⟨fuel,_,run_,Rank.integerKeys _ _ (order d.storage.rep x y) (order d.storage.rep y x)⟩

end Keys.Integer

end ViveProofs.Libraries.IndexedSort
