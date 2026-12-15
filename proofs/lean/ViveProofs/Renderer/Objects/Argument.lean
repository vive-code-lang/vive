-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Machine.Operands
import ViveProofs.Renderer.Workers.Storage

namespace ViveProofs.Renderer.Objects
open Vive Core Reference Native ObjectC.Machine
open C.Objects.Machine (project unpack address ctype)
open C.Scalar (Expr CType)
open Arithmetic (InRange)
variable {ctx : Scope} {c : Cells} {s : Slots} {m : Memory} {r : IntRep} {k : C.Objects.Storage}

def inner (ctx : Scope) (s : Cells) (r : IntRep) :=
  (initial (project ctx.vars s) r).lookup (address ctx.vars)

theorem position (home : ctx.home i = some p) : address ctx.vars p = i := by simp [address,Scope.index home]

theorem projected (shape : ctx.cell k i) (home : ctx.home i = some dst) :
    ∃ v, ctx.vars[i]? = some v ∧ project ctx.vars c i = some ⟨ctype k,unpack (ctype k) c[i]?.join,!v.constant⟩ := by
  have kind := Scope.typeAt shape home
  simp only [C.Objects.Machine.numeric,C.Objects.Machine.kind,Scope.index home,Option.some_bind] at kind
  cases var : ctx.vars[i]? with
  | none => simp [var] at kind
  | some v =>
    simp only [var,Option.map_some',Option.some_bind] at kind
    obtain ⟨type,ty,eq⟩ := Option.map_eq_some'.mp kind
    exact ⟨v,rfl,by simp [project,var,ty,eq]⟩

theorem writable (shape : ctx.cell (.integer r) i) (writing : mutable ctx i) (home : ctx.home i = some p) :
    Writable (project ctx.vars c) (address ctx.vars) p r := by
  obtain ⟨v,loc,cell⟩ := projected (c := c) shape home
  have ok : (!v.constant) = true := by simpa [mutable,loc] using writing
  rw [ok] at cell
  exact ⟨_,by rw [position home]; exact cell⟩

theorem projectedWord (st : Match ctx base m s c) (src : ctx.words.arg a = some expr)
    (h : readArg s a = .ok x) (temps) :
    Renderer.Eval ((C.Scalar.State.mk (project ctx.vars c) temps).lookup (address ctx.vars)) expr .u64 x.toNat := by
  cases a with
  | lit n =>
    cases src
    cases h
    exact eval_literal (word_range x)
  | reg i =>
    obtain ⟨v,read,got⟩ := Result.bind_ok h
    cases v <;> cases got
    obtain ⟨p,site,actual⟩ := Option.bind_eq_some.mp src
    cases actual
    obtain ⟨home,shape⟩ := Scope.access site
    obtain ⟨u,found,has⟩ := st.live (Scope.bound home) read
    rw [shape.1] at has
    cases has with
    | number item norm =>
      cases item
      obtain ⟨v,_,shared⟩ := projected (c:=c) shape home
      change (Expr.load (.outer p)).eval _ = _
      rw [Expr.eval]
      simp only [C.Scalar.State.lookup,position home,shared,found,Option.join]
      change (do return C.Scalar.Number.mk .u64 (← unpack .u64 (some (.number x)))) = _
      simp [unpack,ObjectC.Machine.convert_word,ObjectC.Machine.word_cast]

theorem carrier (got : Workers.raw v = some bits) : Reference.ObjectCodec.Carrier v bits := by
  cases v <;> cases got
  · exact .word
  · exact .octet

private theorem bits_eq (a : Reference.ObjectCodec.Carrier v x) (b : Reference.ObjectCodec.Carrier v y) : x = y := by
  cases a <;> cases b <;> rfl

/-- Physical declaration lookup and scoped scalar evaluation both
    recover the same mathematical integer after the source cast. -/
theorem argument (st : Match ctx base m s c) (kind : ctx.integer r x) (source : ctx.homes.arg x = some e)
    (read : readInteger s x = .ok bits) (dst : IntRep) (castType : target = r ∨ target = IntDomain.word.rep) :
    ∃ n, bits = intWord n ∧ InRange target n ∧
      Renderer.Eval (C.Objects.Machine.lookup ctx.vars c) (.cast (.fixed target) e) (.fixed target) n ∧
      Renderer.Eval (inner ctx c dst) (.cast (.fixed target) e) (.fixed target) n := by
  let t := CType.fixed r
  let n := t.convert bits.toNat
  let out := CType.fixed target
  let value := out.convert bits.toNat
  have range : InRange target value := convert_range out _
  have carry (normal : intWord n = bits) : intWord value = bits := by
    rcases castType with same | word
    · simpa only [value,out,same] using normal
    have eq : value = bits.toNat := by
      unfold value out
      rw [word]
      exact convert_id (word_range bits)
    rw [eq,intWord_nat]
  cases x with
  | lit =>
    cases read
    cases source
    have ok : intWord n = bits := kind
    exact ⟨value,(carry ok).symm,range,eval_cast (eval_literal (word_range bits)) out,eval_cast (eval_literal (word_range bits)) out⟩
  | reg i =>
    obtain ⟨p,home,expr⟩ := Option.bind_eq_some.mp source
    cases expr
    obtain ⟨v,place,raw⟩ := Workers.raw_read read
    obtain ⟨data,found,has⟩ := st.has (Scope.bound home) place
    rw [kind.1] at has
    cases has with
    | number item norm =>
      cases bits_eq item (carrier raw)
      have normal : intWord n = bits := norm
      have ok := carry normal
      refine ⟨value,ok.symm,range,?_,?_⟩
      · apply cast_bits (t := t) (v := n) _ (normal.trans ok.symm) range
        change (Expr.load (.outer p)).eval _ = _
        rw [Expr.eval,ObjectC.Machine.resolved home]
        simp [C.Objects.Machine.scalar,Scope.typeAt kind home,ObjectC.Machine.location home found,C.Objects.Machine.contents,t,n,ctype]
      · apply cast_bits (t := t) (v := n) _ (normal.trans ok.symm) range
        obtain ⟨u,_,store⟩ := projected (c := c) kind home
        change (Expr.load (.outer p)).eval _ = _
        rw [Expr.eval]
        simp only [inner,initial,C.Scalar.State.lookup,C.Scalar.State.enter,position home,store,found]
        dsimp [t,n] at normal
        simp [unpack,t,n,ctype,normal]

end ViveProofs.Renderer.Objects
