-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Owners
import Vive.Compiler.ValueABI.Codec
import ViveProofs.ABI.Mapped.Bodies.Publication
import ViveProofs.ABI.Mapped.Owners.Execution

/-! A native tuple worker receives the words in their declared
slots. On success each corresponding scalar cell can be read
through the public adapter's staged result. -/
namespace ViveProofs.ABI.Mapped.Owners.Words

open Vive.Core Native.MappedC.Bodies Reference Reference.Machine
open Vive.C.Mapped
open Vive.C.Mapped.Body (Space Cells)
open Vive.C.Mapped.Owners (Allocator Ledger)
open Vive.C.Scalar (TupleAdapter TupleResult Destinations Store)
open Vive.Compiler.Rendered.Owners (Form Image)
open Vive.Compiler.ValueABI (entryArgs)
open Vive.Compiler.ValueABI.Rendered (Schema)
open ABI.Mapped.Bodies (Holds)

variable {xs : List UInt64} {ctx : Context} {a : TupleAdapter} {s : Schema} {cells : Cells}
variable {schema : Native.MappedC.Schema} {mem : Memory} {space : Space} {slots : Slots}

def arguments (s : Schema) (xs : List UInt64) := s.args (Vive.Compiler.ValueABI.words xs)

theorem frame (form : Form ctx a s.arity s.width) (size : xs.length = s.arity) :
    (arguments s xs).size = ctx.proc.decl.args.length ∧
      Holds schema space mem (inputs ctx.proc) (Vive.C.Mapped.Words.supplied xs) (entrySlots ctx.proc (arguments s xs)) := by
  have count : (arguments s xs).size = s.arity+s.width := by simp [arguments,Schema.args,entryArgs]
  refine ⟨count.trans form.2.1.1.symm,?_⟩
  intro i t member
  obtain ⟨lt,ty⟩ := form.2.2.1 _ member
  change t = .word at ty
  change i < s.arity at lt
  subst t
  have input : i < xs.length := by omega
  have inside : i < (arguments s xs).size := by omega
  rw [entrySlots,Array.getElem?_append_left inside]
  have val := Tuple.input_at (k := s.width) (Vive.Compiler.ValueABI.words xs) i lt
  change (arguments s xs)[i]? = _ at val
  rw [val]
  simp only [Vive.C.Mapped.Words.supplied,getElem?_pos xs i input,Vive.Compiler.ValueABI.words,getElem!_pos xs i input]
  exact .word

private theorem read (h : Body.field cells i = some v) : TupleAdapter.read (Body.scalars cells) i = some v := by
  obtain ⟨n,word,rfl⟩ := Option.map_eq_some'.mp h
  obtain ⟨data,hit,more⟩ := Option.bind_eq_some.mp word
  cases data <;> try contradiction
  cases Option.some.inj more
  change cells i = _ at hit
  simp [TupleAdapter.read,Body.scalars,hit,guard,Renderer.Workers.word_cast]

theorem results (form : Form ctx a n k) (held : Holds schema space mem (Native.MappedC.Bodies.results ctx.proc true) cells slots) :
    Tuple.Complete n k slots ∧ ∀ i < k, TupleAdapter.read (Body.scalars cells) (n+i) = some ((Tuple.word slots (n+i)).toNat : Int) :=
  ⟨fun i h => (Bodies.field held (form.2.2.2 i (List.mem_range.mpr h))).1,
   fun i h => read (Bodies.field held (form.2.2.2 i (List.mem_range.mpr h))).2⟩

private theorem ranges (dst : Destinations) :
    Vive.C.Mapped.Words.passes .specified dst = Vive.C.Scalar.RangeTest.passes dst := by
  funext r
  cases r <;> rfl

theorem admit (h : Vive.Compiler.ValueABI.Rendered.Shape a name style n k []) :
    Vive.C.Mapped.Words.admit a xs dst = some (a.ranges.all (Vive.C.Scalar.RangeTest.passes dst)) := by
  simp [Vive.C.Mapped.Words.admit,h.checks,Vive.C.Scalar.admitted,ranges]

theorem admission (h : Vive.Compiler.ValueABI.Rendered.Shape a name style n k []) :
    Vive.C.Mapped.Words.admit a xs dst = some true ↔ Tuple.DestinationsOK a dst := by
  rw [admit h,Option.some.injEq]
  exact Tuple.range_decision _ h.ranges

theorem publishes (form : Form ctx a n k) (shape : Vive.Compiler.ValueABI.Rendered.Shape a sym style n k [])
    (held : Holds schema space mem (Native.MappedC.Bodies.results ctx.proc bit) cells slots)
    (src : logical = .ok (.returned bit slots,mem))
    (objects : Tuple.Objects a dst caller) (ok : Tuple.DestinationsOK a dst) :
    Tuple.Behavior style dst caller n k mem logical
      (a.finish dst caller (Vive.C.Mapped.Words.status (.returned bit cells))) := by
  cases bit with
  | false =>
    rw [Vive.C.Mapped.Words.status,TupleAdapter.finish,Tuple.Shape.refused shape]
    exact .refused src
  | true =>
    obtain ⟨all,read_⟩ := results form held
    refine .returned src all ?_
    have done := Tuple.delivered a objects ok (work := Body.scalars cells) (fun i => (Tuple.word slots (n+i)).toNat)
      (by simpa only [shape.outputs,Tuple.Shape.arity shape] using read_)
    rw [shape.resultStyle,shape.outputs] at done
    exact done

end ViveProofs.ABI.Mapped.Owners.Words
