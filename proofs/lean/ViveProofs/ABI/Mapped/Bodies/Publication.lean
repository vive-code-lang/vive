-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.MappedC.Bodies.Entry
import ViveProofs.ABI.Mapped.Bodies.Ordered.Execution
import ViveProofs.ABI.Tuple.Call

/-! Relate incoming application values to their Reference arguments
and read every initialized result from the worker on success. -/
namespace ViveProofs.ABI.Mapped.Bodies
open Vive.Core Native.MappedC Native.MappedC.Bodies Reference Reference.Machine
open Vive.C.Mapped
open Body (Cells Space)
variable {w : Wrapper} {ctx : Context} {u : Inventory} {space : Space} {mem : Memory}
variable {h : Heap} {xs : List Value}

def arguments (xs : List Value) (count : Nat) : Slots := (xs.map some ++ List.replicate count none).toArray

def Represents (schema : Schema) (q : CheckedProc) (w : Wrapper) (space : Space) (h : Heap)
    (mem : Memory) (xs : List Value) :=
  xs.length = w.arity ∧ ∀ {i t}, (i,t) ∈ inputs q → Rep schema space mem t (w.cells h i) xs[i]?

theorem entry (form : Form w ctx) (represented : Represents u.schema ctx.proc w space h mem xs) :
    (arguments xs w.count).size = ctx.proc.decl.args.length ∧
    Holds u.schema space mem (inputs ctx.proc) (w.cells h) (entrySlots ctx.proc (arguments xs w.count)) := by
  constructor
  · simp [arguments,represented.1,form.2.1]
  · intro i t input
    have lt : i < xs.length := by rw [represented.1]; exact form.2.2.1 _ input
    have room : i < (arguments xs w.count).size := by simp [arguments]; omega
    rw [entrySlots,Array.getElem?_append_left room]
    simpa [arguments,List.getElem?_append,lt] using represented.2 input

private theorem field {cells : Cells} {s : Slots} (held : Holds schema space mem row cells s) (at_ : (i,.word) ∈ row) :
    s[i]? = some (some (.word (Tuple.word s i))) ∧ Body.field cells i = some ((Tuple.word s i).toNat : Int) := by
  obtain ⟨x,y,phys,ref,rep⟩ := held.get at_
  cases rep with
  | @word n =>
    have slot : s[i]? = some (some (.word n)) := by
      unfold liveAt at ref
      cases pos : s[i]? with
      | none => simp [pos] at ref
      | some v => cases v <;> simp [pos] at ref; simp [ref]
    simp [Tuple.word,Renderer.Workers.raw,slot,Body.field,Body.word,Body.value,phys]

private theorem reads {f : α → Option β} {g : α → β} {xs : List α} (eq : ∀ x ∈ xs, f x = some (g x)) :
    xs.mapM f = some (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have tail := ih (fun x h => eq x (.tail _ h))
    rw [List.mapM_cons,eq a (.head _),tail]
    rfl

theorem collected (form : Form w ctx) (out : Holds schema space mem (results ctx.proc true) cells slots) :
    Tuple.Complete w.arity w.count slots ∧ Body.fields cells w.arity w.count = some (Tuple.values w.arity w.count slots) :=
  ⟨fun i ok => (field out (form.2.2.2 i (List.mem_range.mpr ok))).1,reads fun i hi => (field out (form.2.2.2 i hi)).2⟩

theorem workers_agree {types : Body.Products}
    (g : Native.MappedC.Bodies.Workers (withSchema graph schema texts types) (name,symbol))
    (size : args.size = g.root.proc.decl.args.length)
    (entry_ : Holds schema space mem (inputs g.root.proc) cells (entrySlots g.root.proc args)) (fuel : Nat) :
    Status schema g.root.proc space mem (exec graph policy fuel (frame g.root.proc args) [] mem)
      (Body.invoke space texts symbol cells fuel (types := types)) := by
  cases g with
  | ordinary group => exact agreementFor group size entry_ fuel
  | ordered cert => exact Ordered.agreement cert size entry_ fuel

theorem publish (form : Form w ctx) (same : Status schema ctx.proc space mem source state)
    (objects : ¬w.byValue → Tuple.Writable (w.destinations h) caller w.count)
    (apart : ¬w.byValue → Tuple.Distinct (w.destinations h) w.count) :
    Tuple.Behavior w.byValue (w.destinations h) caller w.arity w.count mem source (w.observe h caller state) := by
  cases state with
  | undefined => contradiction
  | running => exact .running same
  | returned ok cells =>
    obtain ⟨slots,run_,held⟩ := same
    simp only [Wrapper.observe,Vive.C.Scalar.StatusTest.boolean]
    cases ok with
    | false => exact .refused run_
    | true =>
      obtain ⟨done,values⟩ := collected form held
      rw [if_pos rfl,values]
      exact .returned run_ done (Tuple.publish _ (by simp [Tuple.values]) objects apart)

theorem observed (c : Entry u name w) (same : Status u.schema c.group.root.proc space mem source state)
    (objects : ¬w.byValue → Tuple.Writable (w.destinations h) caller w.count)
    (apart : ¬w.byValue → Tuple.Distinct (w.destinations h) w.count) :
    Tuple.Behavior w.byValue (w.destinations h) caller w.arity w.count mem source (w.observe h caller state) :=
  publish c.form same objects apart

end ViveProofs.ABI.Mapped.Bodies
