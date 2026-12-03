-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Headers.Guarded.Equations

/-! Source rules for a projection used as an argument or
    return value. A call relates each actual to the callee's
    parameter at the same position. The callee's result can
    serve as the receiver of a further projection. -/

namespace ViveProofs.Inference.Headers.Guarded

open Vive.Surface Vive.Surface.Elaboration
open Unification

open Discovery

/-- The optional source position after the expected position
    identifies a result that aliases an original formal or result. -/
inductive Expression (s : Schema) (ns : Lexicon) : Expr → Option Address → Option Address → Equation → Prop where
  | name (hit : ns t.text = some a) : Expression s ns (.name t) expected (some a) (connects a expected)
  | plain (h : Plain s ns e) : Expression s ns e expected none (scalar s ns e expected)
  | project (op : Projection) (normal : Discovery.Ordinary e) (src : Expression s ns e none (some a) φ) :
      Expression s ns (op.read e) (some b) none (both φ (component s op a b))
  | call (single : Unambiguous s.language t) (ordinary : Calls.Named s.language.calls t .unknown)
      (declared : s.plans t.text = some p) (count : args.size = p.inputs.length)
      (children : ∀ i (ok : i < args.size), Expression s ns args[i] (some (t.text,i)) none (fs i)) :
      Expression s ns (.call t args) expected (some (output t.text p))
        (both (operands args.size fs) (connects (output t.text p) expected))
  | erase (h : Expression s ns e expected (some a) φ) : Expression s ns e expected none φ

def Interprets (q : Problem) (vs : Conditional.Variables) (e : Expr) (src ref : Option Address) (φ : Equation) :=
  ∀ v, Location q v src → ∃ i cs, Location q i ref ∧ Conditional.Term (preparedLanguage q) vs e v i cs ∧ Expresses q cs φ

private theorem arguments {args : Array Expr} (sig : q.signatures[k]? = some f) (count : args.size = f.params.size)
    (each : ∀ i (ok : i < args.size), Interprets q vs args[i] (some (k,i)) none (fs i)) :
    let ps := Conditional.pairs args f
    ∃ cs, Expresses q (Conditional.clauses ps cs) (operands args.size fs) ∧
      ∀ a ∈ ps.zipIdx, Conditional.Term (preparedLanguage q) vs a.1.1 (some (Conditional.actual a.1)) none (cs a.2) := by
  classical
  let ps := Conditional.pairs args f
  have length_ : ps.length = args.size := by simp [ps,Conditional.pairs,count]
  have ith (i : Nat) : ∃ cs, ∀ b : i < ps.length, Expresses q cs (fs i) ∧
      Conditional.Term (preparedLanguage q) vs ps[i].1 (some (Conditional.actual ps[i])) none cs := by
    by_cases has : i < args.size
    · have next := reference_param sig i (count ▸ has)
      obtain ⟨v,cs,slot,term,eq⟩ := each i has _ (.here next)
      rw [slot.absent] at term
      exact ⟨cs,fun _ => ⟨eq,by simpa [ps,Conditional.pairs,Conditional.actual] using term⟩⟩
    · exact ⟨[],fun b => (has (length_ ▸ b)).elim⟩
  let cs i := (ith i).choose
  refine ⟨cs,?_,?_⟩
  · rw [←length_]
    exact Expresses.operands ps (fun i b => ((ith i).choose_spec b).1)
  · rintro ⟨a,i⟩ mem
    have at_ : ps[i]? = some a := List.mem_zipIdx_iff_getElem?.mp mem
    obtain ⟨b,rfl⟩ := List.getElem?_eq_some_iff.mp at_
    exact ((ith i).choose_spec b).2

theorem Expression.interprets (h : Expression (schema q) ns e expected ref φ)
    (cat : Catalog q) (tag : Tagged q) (scope : Scope q vs ns) :
    Interprets q vs e expected ref φ := by
  induction h with
  | @name a t expected hit =>
    have current := scope t.text
    rw [hit] at current
    obtain ⟨i,read_,slot⟩ := current.found
    exact fun _ ctx => ⟨_,_,.here slot,.name read_,Expresses.connects slot ctx⟩
  | plain h =>
    exact fun _ ctx => ⟨_,_,.none,.scalar (h.static cat tag scope),Expresses.scalar scope ctx⟩
  | project op normal _ child =>
    intro _ ctx
    obtain ⟨_,rfl,dest⟩ := ctx.found
    obtain ⟨_,cs,linked,shape,eq⟩ := child _ .none
    obtain ⟨_,rfl,src⟩ := linked.found
    exact ⟨_,_,.none,.project op normal shape,eq.both (Expresses.component op src dest)⟩
  | @call t p args fs expected single ordinary declared count _ children =>
    obtain ⟨f,found,rfl⟩ := Option.map_eq_some.mp declared
    have same : args.size = f.params.size := by simpa [layout] using count
    have name := (Headers.procedure ..).mpr ⟨ordinary,found⟩
    have head := (unambiguous_eq tag t).mp single
    obtain ⟨cs,law,terms⟩ := arguments found same children
    have out := output_slot found
    exact fun _ ctx => ⟨_,_,.here out,.procedure head name same terms,law.both (Expresses.connects out ctx)⟩
  | erase _ ih =>
    intro v ctx
    obtain ⟨_,cs,slot,term,eq⟩ := ih v ctx
    obtain ⟨_,rfl,_⟩ := slot.found
    exact ⟨_,cs,.none,.forget term,eq⟩

end ViveProofs.Inference.Headers.Guarded
