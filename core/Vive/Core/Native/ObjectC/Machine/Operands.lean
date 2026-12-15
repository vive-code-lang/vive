-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Machine.Storage

namespace Vive.Core.Native.ObjectC.Machine
open Reference Reference.ObjectCodec
open C.Scalar (Expr Place CType)
open C.Objects (Storage View)
open C.Objects.Machine (Datum Bases ctype)
variable {n i : Nat} {ctx : Scope} {bases : Bases} {m : Memory} {c : Cells} {slots : Slots}

theorem Scope.typeAt (h : ctx.cell k i) (name : ctx.home i = some p) :
    C.Objects.Machine.numeric ctx.vars p = some (ctype k) := by
  simp [C.Objects.Machine.numeric,C.Objects.Machine.kind,Scope.index name,h.2]

theorem Scope.access (h : ctx.address i = some p) : ctx.home i = some p ∧ ctx.cell wide i := by
  obtain ⟨pos,ok⟩ := Option.filter_eq_some.mp h
  exact ⟨pos,of_decide_eq_true ok⟩

theorem Scope.argument (h : ctx.word a) : ctx.words.arg a = ctx.homes.arg a := by
  cases a with
  | lit => rfl
  | reg i =>
    change ctx.cell wide i at h
    have eq : ctx.address i = ctx.home i := by unfold address; cases ctx.home i <;> simp [h,Option.filter]
    simp only [words,homes,ScalarC.Homes.arg,eq]

theorem location (home : ctx.home i = some p) (at_ : c[i]? = some (some x)) :
    C.Objects.Machine.get ctx.vars c p = some x := by
  simp [C.Objects.Machine.get,Scope.index home,at_]

theorem resolved (home : ctx.home i = some p) :
    C.Objects.Machine.lookup ctx.vars c (.outer p) = C.Objects.Machine.scalar ctx.vars c p := by
  have := Scope.direct home
  cases p <;> first | rfl | contradiction

def Eval (ctx : Scope) (c : Cells) (e : Expr) (ty : CType) (v : Int) :=
  e.eval (C.Objects.Machine.lookup ctx.vars c) = some ⟨ty,v⟩

theorem Store.number (st : Match ctx bases m slots c) (slot : liveAt slots i = .ok x)
    (shape : ctx.cell k i) (home : ctx.home i = some p) :
    ∃ raw, Carrier x raw ∧ Normal k raw ∧ Eval ctx c (.load (.outer p)) (ctype k) ((ctype k).convert raw.toNat) := by
  obtain ⟨u,here,rep⟩ := st.live (Scope.bound home) slot
  rw [shape.1] at rep
  cases rep with
  | @number _ bits _ val normalized =>
    refine ⟨_,val,normalized,?_⟩
    simp only [Eval,Expr.eval,resolved home,C.Objects.Machine.scalar,Scope.typeAt shape home,location home here,
      bind,Option.bind,pure,C.Objects.Machine.contents]

theorem Store.view {size : Nat} (st : Match ctx bases m slots c) (slot : readByteView slots i = .ok v)
    (shape : ctx.kind i = .view size) (home : ctx.home i = some p) :
    ∃ d, logical d = v ∧ Live ctx.alignments bases m d size ∧ C.Objects.Machine.descriptor ctx.vars c p = some d := by
  obtain ⟨_,live,read⟩ := Result.bind_ok slot
  obtain ⟨_,pos,eq⟩ := st.live (Scope.bound home) live
  rw [shape] at eq
  cases eq with
  | view valid =>
    exact ⟨_,Except.ok.inj read,valid,by simp [C.Objects.Machine.descriptor,location home pos]⟩

theorem Store.arg (st : Match ctx bases m slots c) (slot : readArg slots a = .ok x)
    (expr : ctx.words.arg a = some t) : Eval ctx c t .u64 x.toNat := by
  cases a with
  | lit val =>
    cases slot; cases expr
    have ok : 0 ≤ (x.toNat : Int) ∧ (x.toNat : Int) ≤ CType.u64.upper := by
      have := UInt64.toNat_lt x
      change _ ∧ (x.toNat : Int) ≤ 18446744073709551615
      omega
    simp [Eval,Expr.eval,ok]
  | reg j =>
    obtain ⟨v,read,got⟩ := Result.bind_ok slot
    cases v <;> cases got
    obtain ⟨p,name,end_⟩ := Option.bind_eq_some.mp expr
    cases end_
    obtain ⟨home,shape⟩ := Scope.access name
    obtain ⟨raw,carrier,_,value⟩ := st.number read shape home
    cases carrier
    change Eval _ _ _ .u64 (CType.u64.convert _) at value
    rwa [convert_word] at value

theorem Store.length (st : Match ctx bases m slots c) (slot : readLength slots i = .ok n_)
    (expr : ctx.len i t) : Eval ctx c t .u64 n_.toUInt64.toNat := by
  obtain ⟨_,live,eq⟩ := Result.bind_ok slot
  obtain ⟨_,pos,val⟩ := st.live (Scope.visible (fun eq => by have := expr.1; simp [eq] at this)) live
  have valid := expr.1
  generalize ctx.kind i = k at val valid
  obtain ⟨p,home,rfl⟩ := Option.map_eq_some'.mp expr.2
  cases val <;> try contradiction
  case' incoming e => cases e <;> try contradiction
  case' incoming.range len | external len _ | «section» len _ =>
    unfold Subarray.size at len
    dsimp only at eq
    rw [←len] at eq
  case' sectionEmpty | incoming.empty =>
    rename_i nil
    unfold Subarray.size at nil
    dsimp only at eq
    rw [nil] at eq
  all_goals cases eq; simp [Eval,Expr.eval,C.Objects.Machine.lookup,C.Objects.Machine.view,Scope.index home,pos,logical]

theorem Store.set (st : Match ctx bases m slots c) (home : ctx.home i = some p) (item : Datum) :
    C.Objects.Machine.set ctx.vars c p item = some (c.set! i (some item)) := by
  have size : i < c.size := by rw [st.size]; exact Scope.bound home
  simp [C.Objects.Machine.set,Scope.index home,guard,size]

theorem Store.put (st : Match ctx bases m slots c) (home : ctx.address i = some p) (x : UInt64) :
    C.Objects.Machine.put ctx.vars c p x.toNat = some (c.set! i (some (.number x))) := by
  obtain ⟨addr,shape⟩ := Scope.access home
  have type_ := Scope.typeAt shape addr
  change _ = some CType.u64 at type_
  simp [C.Objects.Machine.put,type_,C.Objects.Machine.converted,convert_word,word_cast,st.set addr]

theorem Store.assigned (st : Match ctx bases m slots c) (home : ctx.address i = some p) (x : UInt64) :
    Match ctx bases m (slots.set! i (some (.word x))) (c.set! i (some (.number x))) := by
  obtain ⟨addr,shape⟩ := Scope.access home
  apply st.updated (Scope.bound addr)
  rw [shape.1]
  exact .number .word (wide_word x)

end Vive.Core.Native.ObjectC.Machine
