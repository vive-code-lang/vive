-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Layout.Positions.Constructors

/-! A field selection lowers the chosen operand interval from the
    evaluated record. On a packed value it recovers its original vector. -/
namespace ViveProofs.Surface.Layout.Positions
open Vive.Surface Vive.Surface.Layout

open Vive.Surface.Lowering
open Aggregate (fieldValue?)

def baseType (ctx : Context) (e : Expr) := ctx.fn.bind fun f => (f.exprs[e.site.key]?).map (·.type)

def findField (ctx : Context) (ty : Ty) (name : Token) := (recordFields ctx.types ty).find? (·.name == name.text)

private theorem binding (c : Context) (a : Emit α) (f : α → Emit β) :
    (a >>= f) c = (a c >>= fun x => f x c) := rfl

private theorem selectCons_eq (f : Field) (head : α) (tail : Array α) :
    f.selectCons head tail = f.select (#[head] ++ tail) := by
  apply Array.toList_inj.mp
  unfold Field.selectCons Field.select
  split <;> simp_all [Array.toList_extract,List.extract]
  omega

private theorem selected (eval : Eval) (typed : baseType c base = some ty)
    (record : c.types.isRecord ty) (hit : findField c ty name = some f) :
    fieldValue? eval base name c = (eval base c >>= fun v => pure (some (vector c f.type (f.select v.operands)))) := by
  have get : typeOf? base c = pure (baseType c base) := rfl
  unfold fieldValue?
  rw [binding]
  change (pure c.types >>= _) = _
  rw [pure_bind,binding,get,typed,pure_bind]
  unfold findField at hit
  simp only [record,Bool.not_true,Bool.false_eq_true,if_false,find_record_field,hit,selectCons_eq]
  rfl

theorem field_value (eval : Eval) (typed : baseType c base = some ty)
    (record : c.types.isRecord ty) (hit : findField c ty name = some f) :
    Produces c (fieldValue? eval base name) s (some out) t ↔
      ∃ v, Produces c (eval base) s v t ∧ vector c f.type (f.select v.operands) = out := by
  unfold Produces
  rw [selected eval typed record hit,Parser.reads_bind]
  simp only [Parser.reads_pure,Option.some.injEq]
  constructor
  · rintro ⟨v,_,p,eq,rfl⟩;exact ⟨v,p,eq⟩
  · rintro ⟨v,p,eq⟩;exact ⟨v,_,p,eq,rfl⟩

/-- If a constructor's vectors fit their fields, lowering the registered
    projection extracts the selected argument's original vector. -/
theorem projection {eval : Eval} (typed : baseType c base = some ty) (record : c.types.isRecord ty)
    (hit : findField c ty name = some f) (read_ : Produces c (eval base) s input t)
    (packed : input.operands = joined vs) (fit : Segments c.types (c.types.fields ty).toList (chunks vs)) :
    ∃ (i : Nat) (v out : Value),
      (recordFields c.types ty)[i]? = some f ∧ f.name = name.text ∧ vs[i]? = some v ∧
        Produces c (fieldValue? eval base name) s (some out) t ∧ out.operands = v.operands := by
  obtain ⟨i,loc⟩ := Array.mem_iff_getElem?.mp (Array.mem_of_find?_eq_some hit)
  obtain ⟨_,chunk,selected⟩ := fit.record loc
  rw [chunks,List.getElem?_map] at chunk
  obtain ⟨v,at_,rfl⟩ := Option.map_eq_some.mp chunk
  have join : f.select input.operands = v.operands := by
    rw [packed]
    exact Array.toList_inj.mp selected
  let out := vector c f.type v.operands
  have same := Array.find?_some hit
  refine ⟨i,v,out,loc,beq_iff_eq.mp same,at_,?_,?_⟩
  · exact (field_value eval typed record hit).mpr ⟨input,read_,by rw [join]⟩
  · exact operands _ _ (by simp [Value.operands];omega)

end ViveProofs.Surface.Layout.Positions
