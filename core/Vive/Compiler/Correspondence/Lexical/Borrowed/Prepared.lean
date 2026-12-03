-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Borrowed.Carriers
import Vive.Compiler.Correspondence.Lexical.Correctness

/-! A mixed argument list establishes the exact initial slots of the
    selected worker. Its word environment and the view descriptors
    together account for every input. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference
namespace Borrowed

def Declaration.worker (d : Declaration) (q : CheckedProc) (imports : Imports) (encoding := Encoding.packet) : Worker :=
  ⟨q,d.params.length,d.body.result,imports,Initial.expanded q (d.params.ports 0),encoding⟩

def Declaration.entry (d : Declaration) (nominal := false) : Position :=
  let slots := d.params.words 0
  ⟨0,if nominal then [(.named "",⟨slots.map IR.Arg.reg,d.inputs⟩)] else rawAt slots⟩

structure Verified (d : Declaration) (q : CheckedProc) (imports : Imports) (nominal := false) (encoding := Encoding.packet) : Prop where
  carriers : fits d.params q
  abi : ABI q d.params.length (encoding.width d.body.result)
  sound : Implements (d.worker q imports encoding) (Destination.of (d.entry nominal)).accept (invocation d.body) ({} : Edges).resolve

def validate (hints : Hints) (d : Declaration) (q : CheckedProc) (imports : Imports) (nominal := false) (encoding := Encoding.packet) :
    Result (PLift (Verified d q imports nominal encoding)) := do
  if h : fits d.params q ∧ ABI q d.params.length (encoding.width d.body.result) then
    let proof ← deriveProcedure hints (d.worker q imports encoding) d.body (d.entry nominal)
    return ⟨⟨h.1,h.2,proof.down⟩⟩
  throw "physical occupancy differs from the supplied signature"

def supplied (slots : Slots) (k : Nat) (xs : Actuals) :=
  ∀ i x, xs[i]? = some x → slots[k+i]? = some (some x.encode)

private theorem supplied.tail (h : supplied slots k (v::xs)) : supplied slots (k+1) xs := by
  intro i x hi
  simpa only [Nat.add_assoc,Nat.add_comm 1 i] using h (i+1) x hi

private theorem Given.visible (h : Given roots ps xs ws) (read : supplied slots k xs) :
    represents slots ((ps.words k).map IR.Arg.reg) ws ∧ (ps.ports k).hold roots slots := by
  induction h generalizing k with
  | nil => exact ⟨True.intro,Ports.no_ports⟩
  | word _ ih =>
    obtain ⟨words,ports⟩ := ih read.tail
    exact ⟨⟨read 0 _ rfl,words⟩,ports⟩
  | view binding kind_ _ ih =>
    obtain ⟨words,ports⟩ := ih read.tail
    exact ⟨words,List.forall_mem_cons.mpr ⟨⟨_,binding,kind_,read 0 _ rfl⟩,ports⟩⟩

theorem Given.returned (h : Given roots ps xs ws) (ports : (ps.ports k).hold roots slots) :
    returned xs slots k := by
  induction h generalizing k with
  | nil => simp [Borrowed.returned]
  | word _ ih =>
    rintro (_|i) b hit
    · cases hit
    · simpa only [Nat.add_assoc,Nat.add_comm 1 i] using ih ports i b hit
  | view known _ _ ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ports
    rintro (_|i) b hit
    · cases hit
      obtain ⟨d,eq,_,loc⟩ := head
      cases Option.some.inj (known.symm.trans eq)
      exact loc
    · simpa only [Nat.add_assoc,Nat.add_comm 1 i] using ih tail i b hit

theorem Verified.initial {d : Declaration} (ok : Verified d q imports nominal encoding) (h : Given roots d.params xs words)
    (domains : admitted (d.requires nominal) xs) :
    ((Destination.of (d.entry nominal)).accept (rawVars words)).rep (d.worker q imports encoding) graph policy roots (m,host)
      (.next (start q xs (encoding.width d.body.result)) [] m,host) := by
  let w := d.worker q imports encoding
  let args := callArgs xs (encoding.width d.body.result)
  let slots := entrySlots q args
  have count := h.count
  have arity := ok.abi.arity
  have n : args.size = xs.length + (encoding.width d.body.result) := by simp [args,callArgs]
  have size : slots.size = q.decl.slots.length := by simp [slots,entrySlots,Proc.slots,n,count,arity]
  have read (i) (inside : i < xs.length+(encoding.width d.body.result)) : slots[i]? = args[i]? :=
    Array.getElem?_append_left (by omega)
  have supplied_ : supplied slots 0 xs := by
    intro i x here
    have bound := (List.getElem?_eq_some_iff.mp here).1
    rw [Nat.zero_add,read _ (by omega)]
    dsimp only [args,callArgs]
    rw [List.getElem?_toArray,List.getElem?_append_left (by simp; omega),List.getElem?_map,here]; rfl
  obtain ⟨l,ports⟩ := h.visible supplied_
  have loc : Located slots (d.entry nominal).layout (rawVars words) := by
    cases nominal with
    | true =>
      have accepted := Declaration.accepts_iff.mp domains
      rw [Declaration.accepts,h.packet] at accepted
      exact .cons l accepted .nil
    | false =>
      simp only [Declaration.entry,rawAt,h.width,Bool.false_eq_true,↓reduceIte]
      exact .cons l ((Shape.row_iff _).mpr (raw_words words)) .nil
  have fresh : vacant slots w.outputs := by
    intro i mem
    simp [w,Worker.outputs,Declaration.worker,Worker.width] at mem
    rw [read _ (by omega)]
    dsimp only [args,callArgs]
    rw [List.getElem?_toArray,List.getElem?_append_right (by simp; omega)]
    simp [show i-xs.length < (encoding.width d.body.result) by omega]
  have holes : vacant slots (w.vacancies 0) := Worker.holes (by simpa [w,Declaration.worker,Worker.width,count] using n)
  have kept : w.ports.hold roots slots := Initial.expand (by rw [n,count,arity]) ports
  rw [Destination.of_accept]
  exact ⟨⟨.here 0,slots,kept,⟨rfl,size,Position.vacant fresh _,holes,loc⟩,rfl⟩,Reached.initial size⟩

end Borrowed

end Vive.Compiler.Correspondence.Lexical
