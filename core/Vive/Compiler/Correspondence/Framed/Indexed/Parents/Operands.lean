-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Parents.Posted
import Vive.Compiler.Correspondence.Framed.Indexed.Parents.Primary

/-! The individual value reads in a materialized expression.
    A cell may be copied from a short-lived loan, and a field
    is selected by its declared names in the preceding value. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Parents
open Core Reference
open Frame.Order.Serial (Entry Visit)
open FrameOccupancy.Composition (resident)
open Residents (material)

structure Cell (σ : Type) where
  at_ : Visit σ
  raw : Reference.Value
  index : UInt64

def Cell.found (k : Surface.Frame.ElementKind) (rs : List Record) (ty : Ty) (c : Cell σ) (value : Reference.Value) : Prop :=
  match k with
  | .view => ∃ s v, ObjectShape.ofType rs ty = Except.ok s ∧ c.raw = Reference.Value.byteView v ∧
      ObjectCodec.ValueAt s c.at_.mem v c.index.toNat value
  | .resident => resident (material c.raw) c.index.toNat = some value
  | .descriptor => Cells.Selects .descriptor c.at_.mem c.raw c.index.toNat value

structure Fetched (x : Cells.Query) (l : Cells.Layout) (p : Frame.Order.Program) (policy : RunPolicy)
    (oracle : Provider.Oracle σ) (worker : Entry σ) (finish : Visit σ) (value : Reference.Value) (c : Cell σ) : Prop where
  seen : c.at_.here p policy oracle worker l.pc
  earlier : c.at_ = finish ∨ Visit.Before p.graph policy oracle c.at_ finish
  input : liveAt c.at_.slots l.src = .ok c.raw
  read : readArg c.at_.slots l.index.value = .ok c.index
  valueAt : c.found x.kind p.graph.records (Views.kind worker.proc l.dst) value

variable {σ : Type} {p : Frame.Order.Program} {policy : RunPolicy} {oracle : Provider.Oracle σ}
  {worker : Entry σ} {finish : Visit σ} {slots : Slots} {value : Reference.Value} {m : Mark}

private theorem byteInput (h : readByteView slots src = .ok v) : liveAt slots src = .ok (.byteView v) := by
  obtain ⟨_,stored,done⟩ := Result.bind_ok h
  split at done <;> cases done
  exact stored

theorem Single.read (kind : Single x p worker.proc l m) (width : Residents.Width worker)
    (now : finish.here p policy oracle worker m.pc) (read : m.writer.value finish value) :
    ∃ c, Fetched x l p policy oracle worker finish value c := by
  cases kind with
  | view tag layout =>
    obtain ⟨v,i,slot,num,loaded⟩ := read
    refine ⟨⟨finish,.byteView v,i⟩,now,.inl rfl,byteInput slot,num,?_⟩
    rw [tag]
    exact ⟨_,v,layout,rfl,loaded⟩
  | resident tag step =>
    obtain ⟨old,v,seen,before,⟨raw,i,input,num,found⟩,out⟩ := Residents.Held.previous step width now
    have eq : v = value := by
      simpa [fromLoan,Writer.value,readPlace,readRoot,readFields,out,bind,Except.bind,pure,Except.pure] using read
    refine ⟨⟨old,raw,i⟩,seen,.inr before,input,num,?_⟩
    rw [tag,←eq]
    exact found

def Root (x : Cells.Query) (p : Frame.Order.Program) (policy : RunPolicy) (oracle : Provider.Oracle σ)
    (worker : Entry σ) (v : Visit σ) (raw : Reference.Value) :=
  ∃ key fs, PlacePath.parse x.owner = some (.root key fs none) ∧
    Residents.Parent (primary x key fs) p policy oracle worker v (material raw)

theorem Named.root (src : Named x p worker.proc l) (width : Residents.Width worker)
    (now : finish.here p policy oracle worker l.pc) (raw : liveAt finish.slots l.src = .ok value) :
    Root x p policy oracle worker finish value := by
  obtain ⟨k,fs,parsed,origin⟩ := src
  exact ⟨k,fs,parsed,origin.parent width now raw⟩

theorem field_syntax (q : Fields.Query) :
    ∃ fs : List Surface.Token, q.path.rebuild = fs.foldr (fun f e => Surface.Expr.field e f) q.owner ∧
      fs.reverse.map Surface.Token.text = q.names := by
  cases q with
  | mk path _ _ _ => cases path <;> exact ⟨_,rfl,rfl⟩

def inside (ty : Ty) (v : Reference.Value) := if (FieldLoan.owner ty).1 then material v else v

private theorem underlying (held : liveAt slots slot = .ok row) (arg : readRoot slots slot (FieldLoan.owner ty).1 = .ok root) :
    inside ty row = root := by
  unfold inside readRoot at *
  simp only [held,bind,Except.bind] at arg
  split at arg <;> rename_i h <;> simp only [h,↓reduceIte]
  · split at arg <;> cases arg
    rfl
  · cases arg; rfl

def Field.selects (f : Field) (rs : List Record) (q : CheckedProc) (x : Fields.Query) (raw value : Reference.Value) :=
  let ty := Views.kind q f.copy.src
  Residents.Field rs q.decl.layoutSite (FieldLoan.owner ty).2 (inside ty raw) x.names (Views.kind q f.dst) value

theorem Field.Located.readValue (site : Field.Located x p q f) (parent : liveAt slots f.copy.src = .ok raw)
    (get : readPlace slots f.copy.src f.copy.path = .ok value) :
    f.selects p.graph.records q x raw value := by
  obtain ⟨mode,ordinals⟩ := FieldLoan.Layout.of_resolve site.path
  obtain ⟨_,owner,read⟩ := Result.bind_ok get
  rw [mode] at owner
  exact ⟨_,ordinals,by rw [underlying parent owner]; exact read⟩

end Vive.Compiler.Correspondence.Framed.Indexed.Parents
