-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers.Reader
import Vive.Core.Reference.Library.Adapter.Landing

/-! A worker receives the enclosing row, its remaining index
    arguments, and the replacement. Its public slots return the
    revised row, original indices and displaced member on success.
    On refusal they retain the original row, indices and item. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers
open Core Reference Library

def indices (n : Nat) (u : Numbers) := (List.range n).map fun k => some (Reference.Value.word (u k))
def publicSlots (n : Nat) (u : Numbers) (row value : Reference.Value) := (some row :: (indices n u ++ [some value])).toArray
def arguments (n : Nat) (row value : Operand) : Frame :=
  (row.symbol :: ((List.range n).map (fun i => .word (address (.reg i))) ++ [value.symbol])).toArray

theorem arguments_eq {row value : Operand} (x : Input) :
    x.env.structured.slots (arguments n row value) = publicSlots n x.numbers (row.value x.env) (value.value x.env) := by
  unfold arguments publicSlots indices
  simp only [Adapter.Env.slots,List.map_toArray,List.map_cons,List.map_append,List.map_map,List.map_nil,Adapter.Payload.render]
  rfl

def Input.args (x : Input) (n : Nat) := publicSlots n x.numbers x.storage x.item

def Input.Runs (x : Input) (p : Checked) (q : CheckedProc) (path : Path) (n : Nat) :=
  ∃ ok row val fuel, Guarded x.numbers x.storage x.item path ok row val ∧
    Returns p x.policy fuel (Machine.frame q (x.args n)) x.mem ok (publicSlots n x.numbers row val) x.mem

theorem Input.Runs.success {x : Input} (h : x.Runs p q path n)
    (fit : Representable x.numbers x.storage path) (hit : replace x.storage x.item (ords x.numbers path) = some (row,old)) :
    ∃ fuel, Returns p x.policy fuel (Machine.frame q (x.args n)) x.mem true (publicSlots n x.numbers row old) x.mem := by
  obtain ⟨ok,_,_,fuel,got,ran⟩ := h
  have got := got.exact fit
  cases ok with
  | false => have empty := got.1; rw [(replaced hit).1] at empty; cases empty
  | true => cases Option.some.inj (hit.symm.trans got); exact ⟨fuel,ran⟩

theorem Input.Runs.refusal {x : Input} (h : x.Runs p q path n) (absent : select x.storage (ords x.numbers path) = none) :
    ∃ fuel, Returns p x.policy fuel (Machine.frame q (x.args n)) x.mem false (x.args n) x.mem := by
  obtain ⟨ok,_,_,fuel,got,ran⟩ := h
  cases ok with
  | false => obtain ⟨rfl,rfl⟩ := got.2; exact ⟨fuel,ran⟩
  | true => rw [(replaced got.2).1] at absent; cases absent

def Case.args (b : Case) (n : Nat) := arguments n b.spec.before incoming
def Case.result (b : Case) (n : Nat) := arguments n b.spec.after b.spec.displaced

abbrev Case.Done (b : Case) (p : Checked) (q : CheckedProc) (n : Nat) :=
  Adapter.Completion b.world p (Adapter.entry b.world q (b.args n)) 0 b.spec.ok (b.result n) 0

theorem Case.Done.runs {b : Case} (done : b.Done p q n) (x : b.Given) : x.val.Runs p q b.keys n := by
  obtain ⟨initial,result,_⟩ := Case.described x
  have ran := Adapter.Completion.runs done x
  refine ⟨_,_,_,done.cost.bound 0,result,?_⟩
  simp only [Adapter.entry,Case.world,Case.args,Case.result,Adapter.World.structured,Case.env,arguments_eq,initial] at ran
  exact ran

def Case.run? (b : Case) (p : Checked) (q : CheckedProc) (n : Nat) : Option (b.Done p q n) := do
  let proof ← (b.reader p).summarize? q (b.args n) 0
  proof.finish? b.spec.ok (b.result n)

def allCases (keys : Path) (test : Option Nat → Prop) (check : ∀ b, Option (PLift (test b))) :
    Result (PLift (∀ i ∈ branches keys, test i)) := go (branches keys)
where
  go : (xs : List (Option Nat)) → Result (PLift (∀ i ∈ xs, test i))
  | [] => .ok ⟨by simp⟩
  | i::xs => do
    let some proof := check i | throw s!"different resident edit at {i}"
    let rest ← go xs
    return ⟨List.forall_mem_cons.mpr ⟨proof.down,rest.down⟩⟩

def Executable (p : Checked) (q : CheckedProc) (keys : Path) (n : Nat) :=
  ∀ i ∈ branches keys, Nonempty ((Case.mk keys i).Done p q n)

def execute (p : Checked) (q : CheckedProc) (keys : Path) (n : Nat) : Result (PLift (Executable p q keys n)) :=
  allCases keys _ (fun i => ((Case.mk keys i).run? p q n).map fun proved => ⟨⟨proved⟩⟩)

theorem Executable.runs {x : Input} (ok : Executable p q keys n) (shape : Shape p.records ty keys leaf_)
    (input : FrameOccupancy.Composition.Shaped p.records (FrameOccupancy.Composition.layout p.records ty) x.storage) :
    x.Runs p q keys n := by
  obtain ⟨miss,seen⟩ := shape.classify (u:=x.numbers) input
  obtain ⟨checked⟩ := ok miss seen.branch
  exact checked.runs ⟨x,seen⟩

end Vive.Compiler.Correspondence.Framed.Indexed.Edits.Workers

