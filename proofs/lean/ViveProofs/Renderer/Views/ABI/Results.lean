-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.ABI.Call
import ViveProofs.Renderer.Views.ABI.Signature
import ViveProofs.Renderer.Views.ABI.Writes
import ViveProofs.Renderer.Views.Artifact

/-! On a successful return the staged words in the C worker are
    exactly the promised suffix of the source observation. -/
namespace ViveProofs.Renderer.Views.ABI
open Vive Vive.Core Reference Native
open C.Views.Public (Wrapper)
open Compiler.Optimization (observed)
variable {w : Wrapper} {a : Artifact req source root origin profile} {raw : List (Option Reference.Value)}
variable {c : C.Views.Slots} {m : Memory} {j : Nat}

def field (s : List (Option Reference.Value)) (i : Nat) : UInt64 := match s[i]? with
  | some (some (.word x)) => x
  | _ => 0

def fields (w : Wrapper) (s : List (Option Reference.Value)) :=
  (List.range w.outputs.length).map fun j => field s (w.inputs.length+j)

@[simp] theorem length_fields : (fields w raw).length = w.outputs.length := by simp [fields]

def Complete (w : Wrapper) (s : List (Option Reference.Value)) :=
  ∀ j < w.outputs.length, s[w.inputs.length+j]? = some (some (.word (field s (w.inputs.length+j))))

private theorem receivedWord {s : Slots} {i : Nat} (live : Typed.Payload rs .word true s[i]!) :
    ∃ x, s[i]! = some (.word x) ∧ s[i]? = some (some (.word x)) := by
  cases eq : s[i]! with
  | none => simpa [eq] using live.present
  | some v =>
    have typed := live.typed v eq
    cases typed
    refine ⟨_,rfl,?_⟩
    simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?] at eq
    cases found : s[i]? <;> simp [found] at eq
    rw [eq]

private theorem output (sig : Signature q.decl w) (body : WorkerReceipt g q vars true c (some (true,raw)) m)
    (valid : j < w.outputs.length) :
    let i := w.inputs.length+j
    raw[i]? = some (some (.word (field raw i))) ∧ C.Views.readWord c i = some (field raw i) := by
  let i := w.inputs.length+j
  change raw[i]? = _ ∧ C.Views.readWord c i = _
  obtain ⟨s,seen,types,h⟩ := body
  obtain ⟨slot,decl,_,ty,needed⟩ := sig.output j valid
  have has := types i slot decl
  rw [ty,needed] at has
  obtain ⟨x,out,value⟩ := receivedWord has
  have inside : i < q.decl.args.length := (List.getElem?_eq_some_iff.mp decl).1
  have got : raw[i]? = some (some (.word x)) := by
    rw [←(Prod.mk.inj (Option.some.inj seen)).2]
    simp [inside,out]
  change raw[i]? = some (some (.word (field raw i))) ∧ C.Views.readWord c i = some (field raw i)
  simp [got,field,C.Views.readWord,h.atWord value (.inl inside)]

theorem fields_of (sig : Signature q.decl w) (body : WorkerReceipt g q vars true c (some (true,raw)) m) :
    Complete w raw ∧ staged w c = some (fields w raw) :=
  ⟨fun _ v => (output sig body v).1,mapValues (fun _ v => (output sig body (List.mem_range.mp v)).2)⟩

theorem resultFields (body : a.represents true c (some (true,raw)) m) :
    Complete a.header.wrapper raw ∧ staged a.header.wrapper c = some (fields a.header.wrapper raw) :=
  fields_of (signature a.layout) body

theorem status (rep : a.represents good c (some (ok,raw)) m) : good = ok := by
  obtain ⟨_,seen,_⟩ := rep
  exact (Prod.mk.inj (Option.some.inj seen)).1

end ViveProofs.Renderer.Views.ABI
