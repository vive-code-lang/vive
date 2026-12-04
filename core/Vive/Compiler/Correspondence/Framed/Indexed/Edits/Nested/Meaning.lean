-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Edits.Nested.Response
import Vive.Compiler.Correspondence.Framed.FieldRoutes

/-! Read the actual coordinates from their evaluation visits and
    interleave them with the source field names. This named path
    determines the exact ordinals used by the physical update. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Edits.Nested
open Core

inductive Choice where
  | cell (index : UInt64)
  | field (name : String)

def choices (values : List UInt64) (names : List (List String)) :=
  (values.zip names).flatMap fun (i,fs) => Choice.cell i :: fs.map Choice.field

inductive Named (rs : List Record) (origin : String) : Ty → List Choice → List Nat → Ty → Prop
  | end_ : Named rs origin ty [] [] ty
  | cell (kind : ty = .buf elem ∨ ∃ n, ty = .array n elem) (rest : Named rs origin elem ks ps t) :
      Named rs origin ty (.cell i::ks) (i.toNat::ps) t
  | field (selected : FieldLoan.Declared rs origin ty name j sub) (rest : Named rs origin sub ks ps t) :
      Named rs origin ty (.field name::ks) (j::ps) t

private theorem element (first : ty = Ty.buf a ∨ ∃ i, ty = Ty.array i a)
    (second : ty = Ty.buf b ∨ ∃ j, ty = Ty.array j b) : a = b := by
  rcases first with rfl|⟨_,rfl⟩ <;> rcases second with same|⟨_,same⟩ <;> cases same <;> rfl

theorem Named.unique (path : Named rs file ty choices_ is leaf) (other : Named rs file ty choices_ js t) :
    is = js ∧ leaf = t := by
  induction path generalizing js t with
  | end_ => cases other; exact ⟨rfl,rfl⟩
  | cell kind _ ih =>
    cases other with
    | cell alt rest =>
      cases element kind alt
      obtain ⟨rfl,rfl⟩ := ih rest
      exact ⟨rfl,rfl⟩
  | field selected _ ih =>
    cases other with
    | field alt rest =>
      obtain ⟨rfl,rfl⟩ := selected.named alt
      obtain ⟨rfl,rfl⟩ := ih rest
      exact ⟨rfl,rfl⟩

private def pick (numbers : Workers.Numbers) : Workers.Label → Choice
  | .index k => .cell (numbers.value k)
  | .field s => .field s

private theorem names (h : Workers.Spells rs origin ty ks path leaf) :
    Named rs origin ty (ks.map (pick u)) (Workers.ords u path) leaf := by
  induction h with
  | done => exact .end_
  | field field _ _ _ ih => exact .field field ih
  | array _ ih => exact .cell (.inr ⟨_,rfl⟩) ih
  | buffer _ ih => exact .cell (.inl rfl) ih

private def values (xs : List Index) (u : Workers.Numbers) := xs.map fun r => u.value r.value.saved

private theorem resolved (xs : List Index) :
    (Workers.labels (xs.map fun j => (j.value.saved,j.fields))).map (pick u) =
      choices (values xs u) (xs.map Index.fields) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih =>
    simpa [choices,values,Workers.labels,List.map_map,Function.comp_def,pick] using ih

private theorem fields (ready : Prepared w p q a) : a.indices.map Index.fields = w.path.selectors := by
  have equal := congrArg (List.map Prod.snd) ready.1
  have count := w.original.2.2
  simpa [Store.selectors,Index.syntax,List.map_map,Function.comp_def,List.map_snd_zip (Nat.le_of_eq count.symm)] using equal

private theorem sampled {u : Workers.Numbers} (xs : List Index) (h : ∀ j ∈ xs, j.at_ points = .ok (u.value j.value.saved)) :
    xs.mapM (Index.at_ points) = .ok (values xs u) := by
  induction xs with
  | nil => rfl
  | cons j js ih =>
    obtain ⟨one,others⟩ := List.forall_mem_cons.mp h
    rw [List.mapM_cons,one,ih others]
    rfl

theorem Performed.authored {plan : Plan} (ran : Performed p policy oracle worker ks v a plan out)
    (decl : Declared w p worker.proc a plan) (ready : Prepared w p worker.proc a) :
    ∃ ns, a.indices.mapM (Index.at_ out.points) = .ok ns ∧ ns.length = w.path.coordinates.length ∧
      Named p.graph.records worker.proc.decl.origin plan.ty (choices ns w.path.selectors) (plan.ordinals out.input) plan.leaf := by
  let u := out.input.numbers
  refine ⟨values a.indices u,sampled _ (fun _ mem => ran.coordinate decl mem),?_,?_⟩
  · have count := congrArg List.length (fields ready)
    simpa [values,PlacePath.lengths] using count
  · rw [←fields ready,←resolved]
    exact names decl.selected

/-- A client can choose the path by evaluating the original coordinate
    expressions at their visits and resolving the authored field names. -/
theorem Performed.named_result {plan : Plan} (ran : Performed p policy oracle worker ks v a plan out)
    (decl : Declared w p worker.proc a plan) (ready : Prepared w p worker.proc a)
    (read : a.indices.mapM (Index.at_ out.points) = .ok ns)
    (route_ : Named p.graph.records worker.proc.decl.origin plan.ty (choices ns w.path.selectors) ords ty)
    (fit : plan.buffered = true → out.input.cells.size < UInt64.size) :
    Workers.Resulting out.input.storage out.input.item ords out.result.ok out.result.next out.result.old := by
  obtain ⟨_,seen,_,path⟩ := ran.authored decl ready
  cases Except.ok.inj (seen.symm.trans read)
  rw [(route_.unique path).1]
  exact ran.exact fit

end Vive.Compiler.Correspondence.Framed.Indexed.Edits.Nested
