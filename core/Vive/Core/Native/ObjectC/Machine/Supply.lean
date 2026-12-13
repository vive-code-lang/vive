-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Correspondence
import Vive.Core.Native.ObjectC.Machine.Operands
import Vive.Core.Native.ObjectC.Machine.Numbers

namespace Vive.Core.Native.ObjectC.Machine
open Reference Reference.ObjectCodec
open C.Objects (View Inputs)
open C.Objects.Machine (Datum Bases ctype)
variable {ctx : Scope} {base : Bases} {m : Memory} {c : Cells} {slots : Slots}

/-- Object transfers with scalar or view destinations are parametric
    in the interpretation of elements used by an array fill. -/
def project (f : Datum → Value) (ctx : Scope) (c : Cells) (base : Bases) :=
  (C.Objects.Machine.env ctx.vars c base).map f

private theorem domain (w : UInt64) : (0 ≤ (w.toNat : Int) && (w.toNat : Int) < 2^64) = true := by
  have bound := UInt64.toNat_lt w
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  omega

private theorem admitted {e : C.Scalar.Expr} {in_ : Inputs α} {x : C.Scalar.Number}
    (val : e.eval in_.vars = some x) (ok : (0 ≤ x.val && x.val < 2^64) = true) :
    in_.word e = some (intWord x.val) := by
  simp only [C.Objects.Inputs.word,val,bind,Option.bind,pure,guard,ok,if_true]

theorem Eval.word (h : Eval ctx c e .u64 w.toNat) :
    (C.Objects.Machine.env ctx.vars c base).word e = some w :=
  (admitted (in_ := C.Objects.Machine.env ctx.vars c base) (x := ⟨.u64,w.toNat⟩) h (domain w)).trans (congrArg some (word_cast w))

theorem Store.argument {arg : Arg} (h : Match ctx base m slots c) (spec : ctx.word arg)
    (has : ctx.homes.arg arg = some e) (src : readArg slots arg = .ok i) :
    WordAt ctx.homes (project f ctx c base) slots arg i := by
  have rd := h.arg src ((ctx.argument spec).trans has)
  refine ⟨src,?_⟩
  rw [has]
  exact Eval.word (base := base) rd

theorem Store.descriptor (h : Match ctx base m slots c) (shape : ctx.kind a = .view stride)
    (home : ctx.homes.place a = some p) (read : readByteView slots a = .ok v) :
    ∃ d, ViewAt ctx.homes (project f ctx c base) slots a d ∧ logical d = v ∧ Live ctx.alignments base m d stride := by
  obtain ⟨d,eq,live,get⟩ := h.view read shape home
  exact ⟨d,⟨eq.symm ▸ read,by rw [home]; exact get⟩,eq,live⟩

theorem Store.incoming (h : Match ctx base m slots c) (shape : ctx.scalar a ty)
    (home : ctx.homes.place a = some p) (read : liveAt slots a = .ok x) :
    Incoming (project f ctx c base) p (.scalar ty) x := by
  unfold Scope.scalar at shape
  cases kind_ : stage (.scalar ty) <;> simp only [kind_] at shape
  obtain ⟨_,carrier,normal,number⟩ := h.number read shape home
  simp only [Incoming,kind_]
  exact ⟨_,_,number,carrier,normal.bits⟩

theorem Store.aggregate (h : Match ctx base m slots c) (k : ctx.kind a = .object t)
    (read : liveAt slots a = .ok x) :
    ∃ data, c[a]? = some (some (.inline data)) ∧ data.size = t.layout.size ∧ Packed data t 0 x := by
  obtain ⟨val,where_,item⟩ := h.live (Scope.named k) read
  rw [k] at item
  cases item with | packed width val => exact ⟨_,where_,width,val⟩

theorem Store.incomingData (h : Match ctx base m slots c) (decl : ctx.data a t)
    (home : ctx.homes.place a = some p) (read : liveAt slots a = .ok x) :
    Incoming (project f ctx c base) p t x := by
  cases t with
  | scalar => exact h.incoming decl home read
  | array | product =>
    obtain ⟨data,loc,width,val⟩ := h.aggregate decl.1 read
    refine ⟨data,?_,by omega,val.raw⟩
    change C.Objects.Machine.aggregate ctx.vars c p = some data
    simp [C.Objects.Machine.aggregate,location home loc]

theorem Store.supply (h : Match ctx base m slots c) (rule : ctx.object op)
    (parsed : expected ctx.homes op y n whole = some cmd) (ran : runOp policy slots m (.object op) = .ok effect) :
    ObjectC.Operands ctx.homes (project f ctx c base) slots m op := by
  cases op with
  | beginPrefix | openPrefix | closePrefix | pushPrefix | popPrefix | fill | lend | restore => contradiction
  | reborrow d a =>
    obtain ⟨_,src,_⟩ := Result.bind_ok ran
    obtain ⟨_,_,more⟩ := Option.bind_eq_some.mp parsed
    obtain ⟨_,home,_⟩ := Option.bind_eq_some.mp more
    obtain ⟨_,pos,item⟩ := h.live (Scope.bound home) src
    have view := rule.2
    generalize ctx.kind a = k at item view
    cases item <;> try contradiction
    refine .whole src ?_ .window
    rw [home]
    simp [project,Inputs.map,C.Objects.Machine.env,C.Objects.Machine.descriptor,location home pos]
  | view d a o l layout =>
    obtain ⟨old,src,raw⟩ := Result.bind_ok ran
    obtain ⟨start,off,raw⟩ := Result.bind_ok raw
    obtain ⟨len,n_,_⟩ := Result.bind_ok raw
    obtain ⟨_,_,more⟩ := Option.bind_eq_some.mp parsed
    obtain ⟨_,home,more⟩ := Option.bind_eq_some.mp more
    obtain ⟨_,first,more⟩ := Option.bind_eq_some.mp more
    obtain ⟨_,count,_⟩ := Option.bind_eq_some.mp more
    obtain ⟨v,ptr,_,live⟩ := h.descriptor rule.1 home src
    have valid := live.resident.valid
    have span := live.span
    have fits : v.start.toNat + v.length.toNat * layout.parentStride ≤ m.regions[v.region]!.size := valid.2.1
    exact .window ptr (h.argument rule.2.2.1 first off) (h.argument rule.2.2.2.1 count n_) valid
      (fun bytes => live.alignment _ (rule.2.2.2.2 bytes)) (show (base v.region).toNat + _ + _ ≤ _ by omega)
  | project d a i pr =>
    obtain ⟨_,src,raw⟩ := Result.bind_ok ran
    obtain ⟨_,idx,_⟩ := Result.bind_ok raw
    obtain ⟨_,home,more⟩ := Option.bind_eq_some.mp parsed
    obtain ⟨_,arg,_⟩ := Option.bind_eq_some.mp more
    obtain ⟨v,ptr,_,bound⟩ := h.descriptor rule.1 home src
    exact .project ptr (h.argument rule.2.2 arg idx) bound.resident
  | read d a i s =>
    obtain ⟨_,src,raw⟩ := Result.bind_ok ran
    obtain ⟨_,idx,_⟩ := Result.bind_ok raw
    obtain ⟨_,home,more⟩ := Option.bind_eq_some.mp parsed
    obtain ⟨_,arg,_⟩ := Option.bind_eq_some.mp more
    obtain ⟨v,ptr,_,bound⟩ := h.descriptor rule.1 home src
    exact .read ptr (h.argument rule.2.2 arg idx) bound.resident
  | write d i src s =>
    obtain ⟨logical_,dst,raw⟩ := Result.bind_ok ran
    obtain ⟨j,idx,raw⟩ := Result.bind_ok raw
    obtain ⟨_,home,more⟩ := Option.bind_eq_some.mp parsed
    obtain ⟨_,arg,_⟩ := Option.bind_eq_some.mp more
    obtain ⟨v,ptr,eq,live⟩ := h.descriptor rule.1 home dst
    refine .write ptr (h.argument rule.2.2 arg idx) live.resident ?_
    intro p hit source
    have enough : ¬j.toNat ≥ logical_.length := by rw [←eq]; exact Nat.not_le.mpr (UInt64.lt_iff_toNat_lt.mp hit)
    dsimp only at raw
    have ext : logical_.external := by rw [←eq]; rfl
    simp only [enough,decide_false,ext,Bool.not_true,Bool.or_false,Bool.false_eq_true,↓reduceIte] at raw
    simp only [pure_bind] at raw
    obtain ⟨x,get,_⟩ := Result.bind_ok raw
    exact ⟨x,get,h.incomingData rule.2.1 source get⟩

end Vive.Core.Native.ObjectC.Machine
