-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Slices.Capture

namespace ViveProofs.Libraries.Slices

open Vive.Core Reference Library IndexedSort

/-- Contracts quantify the complete caller-visible state after any
    sufficient execution budget, including both output slots of a split. -/
def Basic.contract (p : Checked) (q : CheckedProc) (op : Basic) : Prop := ∀ (pol : RunPolicy) (m : Memory) (v : View),
  match op with
  | .region | .vector => ∀ src lo hi, v.Origin src → lo < UInt64.size → hi < UInt64.size →
    Publishes p pol q m (Region.args src lo hi) (Region.bounds v lo hi)
  | .whole => ∀ src, v.Origin src → Publishes p pol q m (Region.unbounded src) v.slot
  | .get => ∀ i, i < UInt64.size → Publishes p pol q m (Item.indexed v i) (v.item? i)
  | .empty => Decides p pol q m (Item.args v) (v.n = 0)
  | .first => Publishes p pol q m (Item.args v) (v.item? 0)
  | .last => Publishes p pol q m (Item.args v) (v.item? (v.n-1))
  | .atIndex => ∀ i, i < UInt64.size → Publishes p pol q m (Split.args v i) (Split.middle v i)
  | .splitFirst => Publishes p pol q m (Split.pair v) (Split.head v)
  | .splitLast => Publishes p pol q m (Split.pair v) (Split.tail v)

theorem Basic.correct (op : Basic) (body : Body q op.code op.locals) : op.contract p q := by
  intro pol m v
  cases op with
  | region | vector => exact fun _ _ _ => Region.sub body
  | whole => exact fun _ => Region.whole body
  | get => exact Item.get body
  | first => exact Item.first body
  | last => exact Item.last body
  | empty => exact Item.empty body
  | atIndex => exact Split.split v body
  | splitFirst => exact Split.first v body
  | splitLast => exact Split.last v body

open StructuralKeys (Plan Use Declared bit)

/-- The traversal is derived from the original element declaration.
    Its ready predicate constrains only the inspected fields. -/
def WithKey (rs : List Record) (ty : Ty) (use : Use) (spec : Plan → Prop) := ∃ key, Declared rs use ty key ∧ spec key

theorem WithKey.declared (h : WithKey rs ty use spec) (key : Declared rs use ty k) : spec k := by
  obtain ⟨_,same,valid⟩ := h
  exact same.unique key ▸ valid

def Match.contract (rs : List Record) (p : Checked) (q : CheckedProc) (ty : Ty) : Match → Prop
  | .equal => ∀ pol m a b, WordEquality.Words a → WordEquality.Words b →
    Decides p pol q m (WordEquality.args a b) (WordEquality.region a = WordEquality.region b)
  | .same => WithKey rs ty .structural fun key => ∀ pol m (a b : View), a.Valid key → b.Valid key →
    Decides p pol q m (Ends.args a b) (Equal.Same key a b)
  | .contains => WithKey rs ty .structural fun key => ∀ pol m (v : View) x, v.Valid key → key.Ready x →
    Decides p pol q m (Contains.args v x) (Contains.Member key v x)
  | .find => WithKey rs ty .structural fun key => ∀ pol m (v : View) x, v.Valid key → key.Ready x →
    Produces p pol (Machine.frame q (Contains.args v x none)) m (Contains.position key v x m)
  | .sorted => WithKey rs ty .ordering fun key => ∀ pol m (v : View), v.Valid key →
    Decides p pol q m (OrderTest.args v) (Sorted key.order v.read v.n)
  | .check side => WithKey rs ty .structural fun key => ∀ pol m (v pat : View), v.Valid key → pat.Valid key →
    Decides p pol q m (Ends.args v pat) (side.Matches key v pat)
  | .strip side => WithKey rs ty .structural fun key => ∀ pol m (v pat : View), v.Valid key → pat.Valid key →
    Strip.Strips v pat side key p pol q m (Ends.args v pat)

theorem Match.correct (op : Match) (g : op.Implementation rs p q ty) : op.contract rs p q ty := by
  cases op with
  | equal => exact fun _ _ _ _ => WordEquality.run g.down
  | same => exact ⟨_,g.edge.witness.declared,fun _ _ _ _ => Equal.run g⟩
  | contains => exact ⟨_,g.witness.declared,fun _ _ _ _ a b => Contains.run g a b⟩
  | find => exact ⟨_,g.witness.declared,fun _ _ _ _ a b => Contains.find g a b⟩
  | sorted => exact ⟨_,g.witness.declared,fun _ _ _ a => OrderTest.run g a⟩
  | check _ => exact ⟨_,g.worker.witness.declared,fun _ _ _ _ => Ends.Test.run g⟩
  | strip _ => exact ⟨_,g.worker.edge.witness.declared,fun _ _ _ _ => Ends.Remove.run g⟩

def Routine.contract (rs : List Record) (p : Checked) (q : CheckedProc) (ty : Ty) : Routine → Prop
  | .basic b => b.contract p q
  | .matching k => k.contract rs p q ty
  | .bound side => WithKey rs ty .ordering fun key => ∀ pol m (v : View) x, v.Valid key → key.Ready x →
    ∃ fuel pos, Returns p pol fuel (Machine.frame q (Contains.args v x none)) m true (Contains.args v x (reg pos)) m ∧
      Bounds.Answer side key v x pos
  | .binary => WithKey rs ty .ordering fun key => ∀ pol m (v : View) x, v.Valid key → key.Ready x →
    ∃ fuel pos found, Returns p pol fuel (Machine.frame q (Binary.args v x none none)) m true
      (Binary.args v x (reg pos) (word (bit found))) m ∧ Binary.Answer key v x pos found

theorem Routine.correct (op : Routine) (g : op.Implementation rs p q ty) : op.contract rs p q ty := by
  cases op with
  | basic b => exact b.correct g.down
  | matching k => exact k.correct g
  | bound _ => exact ⟨_,g.worker.witness.declared,fun _ _ _ _ => Bounds.Named.run g⟩
  | binary => exact ⟨_,g.bound.worker.witness.declared,fun _ _ _ _ => Binary.run g⟩

theorem Verified.sound (h : Verified rs p q) (op : Routine) (name : q.decl.sourceName = op.name) :
    ∃ ty, q.decl.args.map (·.ty) ∈ op.signatures rs ty ∧ op.contract rs p q ty := by
  obtain ⟨worker⟩ := h op name
  exact ⟨worker.ty,worker.params,op.correct worker.implementation⟩

/-- Successful source certification gives the typed signature and
    functional contract for each applicable worker. -/
theorem Certificate.contract (c : Certificate files root) (worker : q ∈ c.source.selected.graph.procs) (op : Routine)
    (name : q.decl.sourceName = op.name) :
    ∃ ty, q.decl.args.map (·.ty) ∈ op.signatures c.source.input.records ty ∧ op.contract c.source.input.records c.source.selected.graph q ty :=
  (c.workers q worker).sound op name

end ViveProofs.Libraries.Slices
