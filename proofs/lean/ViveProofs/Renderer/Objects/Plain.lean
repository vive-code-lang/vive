-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Machine.Object
import Vive.Core.Reference.Library.Bytes.Order.Guard.Loop
import ViveProofs.Renderer.Words.Algebra

namespace ViveProofs.Renderer.Objects
open Vive Core Reference Native ObjectC.Machine
open C.Objects.Machine (Block)
variable {ctx : Scope} {c : Cells} {s : Slots} {m : Memory} {n : UInt64}

theorem assigned (h : Match ctx base m s c) (dst : ctx.address i = some p)
    (val : ObjectC.Machine.Eval ctx c x ty n.toNat) :
    Follows ctx base m c (some i) ⟨true,s.set! i (some (.word n)),m⟩ y z
      ((Block.assign p x y).eval ctx.vars c m.regions base) := by
  refine ⟨_,?_,h.assigned dst n,id,.set trivial⟩
  unfold ObjectC.Machine.Eval at val
  simp [Block.eval,val,h.put dst n]

theorem branch (h : Match ctx base m s c) (eq : ctx.comparison f a d = some v)
    (ran : runOp policy s m (.cmp f a d) = .ok out) :
    Follows ctx base m c none out yes no ((Block.branch v yes no).eval ctx.vars c m.regions base) := by
  obtain ⟨_,left,more⟩ := Option.bind_eq_some.mp eq
  obtain ⟨_,right,end_⟩ := Option.bind_eq_some.mp more
  cases end_
  obtain ⟨x,read,rest⟩ := Result.bind_ok ran
  obtain ⟨z,rhs,choose⟩ := Result.bind_ok rest
  cases choose
  have term := Words.cmp f (h.arg read left) (h.arg rhs right)
  refine ⟨c,?_,h,id,.same⟩
  unfold Renderer.Test at term
  simp only [Block.eval,C.Objects.Machine.test,term,Option.map_some']
  cases f.eval x z <;> rfl

private theorem jump (h : Match ctx base m s c) (target : moves ctx label (.step op y z))
    (ran : runOp policy s m op = .ok out) :
    Follows ctx base m c (writesSlot op) out (C.label y) (C.label z) ((Block.jump label).eval ctx.vars c m.regions base) := by
  cases op <;> try contradiction
  case drop i =>
    obtain ⟨v,live,finish⟩ := Result.bind_ok ran
    cases finish
    obtain ⟨bound,rfl⟩ := target
    rw [h.release bound live]
    exact ⟨_,rfl,h.clear i,id,.same⟩
  case clear i => cases ran; cases target; exact ⟨_,rfl,h.clear i,id,.same⟩
  case endLoans loans => cases ran; cases target; exact ⟨_,rfl,h.retire loans,id,.same⟩

open ObjectC (logical Resident)
open C.Objects.Machine (equalBytes)
open Library.Bytes.Order (Pair)
open Library.Bytes.Order.Guard (same same_iff)

private theorem compareBytes (ha : Resident m a 1) (hb : Resident m b 1) :
    equalBytes m.regions a b = some (same ⟨logical a,logical b,m⟩) := by
  let p : Pair := ⟨logical a,logical b,m⟩
  have law : same p ↔ a.length.toNat = b.length.toNat ∧
      ∀ i < a.length.toNat, m.regions[a.region]![a.start.toNat+i]! = m.regions[b.region]![b.start.toNat+i]! := by
    rw [same_iff]
    change (a.length.toNat = b.length.toNat ∧ ∀ i < min a.length.toNat b.length.toNat, _) ↔ _
    by_cases h : a.length.toNat = b.length.toNat <;> simp [h,p,Pair.a,Pair.b,Library.Bytes.byte,logical]
  change equalBytes m.regions a b = some (same p)
  by_cases len : a.length.toNat = b.length.toNat
  · have aa : a.start.toNat + a.length.toNat ≤ m.regions[a.region]!.size := by
      simpa [logical,Interleaving.Objects.scale] using ha.valid.2.1
    have bb : b.start.toNat + a.length.toNat ≤ m.regions[b.region]!.size := by
      simpa [len,logical,Interleaving.Objects.scale] using hb.valid.2.1
    by_cases z : a.length.toNat = 0
    · have yes : same p := law.mpr ⟨len,by simp [z]⟩
      simp [equalBytes,←len,z,yes]
    simp only [equalBytes,if_neg (show ¬a.length.toNat ≠ b.length.toNat from fun h => h len),if_neg z,ha.region,hb.region,
      guard,aa,bb,and_self,↓reduceIte,bind,pure,Option.pure_def,Option.some_bind,Option.some.injEq]
    apply Bool.eq_iff_iff.mpr
    rw [law,List.all_eq_true]
    simp [len]
  · have no : same p = false := Bool.eq_false_iff.mpr fun h => len (law.mp h).1
    simp [equalBytes,len,no]

private theorem compareStep (st : Match ctx base m s c)
    (dst : ctx.address i = some p) (kx : ctx.kind a = .view 1) (left : ctx.home a = some x)
    (ky : ctx.kind b = .view 1) (right : ctx.home b = some z)
    (ran : runOp policy s m (.equalViews i a b) = .ok out) :
    Follows ctx base m c (some i) out yes no ((Block.equal p x z yes).eval ctx.vars c m.regions base) := by
  obtain ⟨flag,comp,done⟩ := Result.bind_ok ran
  obtain ⟨_,read,more⟩ := Result.bind_ok comp
  obtain ⟨_,pos,rep⟩ := st.live (Scope.bound left) read
  rw [kx] at rep
  cases rep with
  | @view a' _ live =>
    obtain ⟨_,other,_⟩ := Result.bind_ok more
    obtain ⟨b',rfl,live',get⟩ := st.view other ky right
    have got : C.Objects.Machine.descriptor ctx.vars c x = some a' := by
      simp [C.Objects.Machine.descriptor,location left pos]
    have agrees := Library.Bytes.Order.Guard.result ⟨logical a',logical b',m⟩ read other
    have eq := Except.ok.inj (agrees.symm.trans comp)
    cases done
    let word : UInt64 := if flag then 1 else 0
    refine ⟨_,?_,st.assigned dst word,id,.set trivial⟩
    have write_ := st.put dst word
    simp only [Block.eval,got,get,Option.bind_eq_bind,Option.some_bind,compareBytes live.resident live'.resident,eq]
    cases flag <;> simp [word] at write_ ⊢ <;> rw [write_] <;> rfl

theorem plainStep (h : Match ctx base m s c) (ref : plain ctx (.step op y z) b)
    (ran : runOp policy s m op = .ok out) :
    Follows ctx base m c (writesSlot op) out (C.label y) (C.label z) (b.eval ctx.vars c m.regions base) := by
  cases b <;> try contradiction
  case ret | byte | packed | fragment | object => cases op <;> contradiction
  case jump => exact jump h (by cases op <;> exact ref) ran
  case assign =>
    cases op <;> try contradiction
    obtain ⟨dst,read,rfl⟩ := ref
    obtain ⟨n,len,done⟩ := Result.bind_ok ran
    cases done
    exact assigned h dst (h.length len read)
  case equal =>
    cases op <;> try contradiction
    obtain ⟨dst,kx,left,ky,right,rfl⟩ := ref
    exact compareStep h dst kx left ky right ran
  case branch =>
    cases op <;> try contradiction
    obtain ⟨test,rfl,rfl⟩ := ref
    exact branch h test ran

end ViveProofs.Renderer.Objects
