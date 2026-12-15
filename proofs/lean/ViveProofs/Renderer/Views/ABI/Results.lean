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
open ViewC (wordCarrier)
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

private theorem receivedScalar {s : Slots} {i : Nat} (live : Typed.Payload rs ty true s[i]!)
    (scalar : wordCarrier ty) :
    ∃ x, s[i]! = some (.word x) ∧ s[i]? = some (some (.word x)) := by
  cases eq : s[i]! with
  | none => simpa [eq] using live.present
  | some v =>
    have typed := live.typed v eq
    have word_ : ∃ x, v = .word x := by
      have layout : FrameOccupancy.Composition.layout rs ty = .word := by
        by_cases flag : ty = .boolean
        · subst ty; rfl
        simp only [wordCarrier,Ty.hostResultCarrier,beq_iff_eq,flag,↓reduceIte] at scalar
        exact wideLayout scalar
      rw [layout] at typed
      cases typed
      exact ⟨_,rfl⟩
    obtain ⟨x,rfl⟩ := word_
    refine ⟨x,rfl,?_⟩
    simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?] at eq
    cases found : s[i]? <;> simp [found] at eq
    rw [eq]

theorem received (body : WorkerReceipt g q vars ok c (some (ok,raw)) m)
    (decl : q.decl.args[i]? = some slot) (ty : wordCarrier slot.ty) (needed : q.decl.liveOnExit ok slot) :
    raw[i]? = some (some (.word (field raw i))) ∧ C.Views.readWord c i = some (field raw i) := by
  obtain ⟨s,seen,types,h⟩ := body
  have has := types i slot decl
  rw [needed] at has
  obtain ⟨x,out,value⟩ := receivedScalar has ty
  have inside : i < q.decl.args.length := (List.getElem?_eq_some_iff.mp decl).1
  have got : raw[i]? = some (some (.word x)) := by
    rw [←(Prod.mk.inj (Option.some.inj seen)).2]
    simp [inside,out]
  change raw[i]? = some (some (.word (field raw i))) ∧ C.Views.readWord c i = some (field raw i)
  simp [got,field,C.Views.readWord,h.atWord value (.inl inside)]

private theorem output (sig : Signature q.decl w) (body : WorkerReceipt g q vars true c (some (true,raw)) m)
    (valid : j < w.outputs.length) :
    let i := w.inputs.length+j
    raw[i]? = some (some (.word (field raw i))) ∧ C.Views.readWord c i = some (field raw i) := by
  obtain ⟨slot,decl,_,ty,needed⟩ := sig.output j valid
  exact received body decl ty needed

private theorem designated {p : Proc} (declared : p.errorSlots value = some indices) (hit : some i ∈ indices) :
    ∃ slot, p.args[i]? = some slot ∧ slot.live = false ∧ p.liveOnExit false slot := by
  unfold Proc.errorSlots at declared
  cases value <;> simp only [Bool.false_eq_true,guard,↓reduceIte,Option.bind_none,Option.bind_some] at declared
  · contradiction
  · rw [Proc.withHostExit_eq] at declared
    split at declared <;> try contradiction
    simp at declared
    subst indices
    obtain ⟨⟨slot,k⟩,mem,eq⟩ := List.mem_map.mp hit
    obtain ⟨mem,fresh⟩ := List.mem_filter.mp mem
    simp only at eq
    split at eq
    · rename_i live
      cases Option.some.inj eq
      exact ⟨slot,by simpa using List.mem_zipIdx_iff_getElem?.mp mem,by simpa using fresh,live⟩
    · contradiction

theorem rejected_of (sig : Signature q.decl w) (errors : w.errors = q.decl.errorSlots w.byValue)
    (body : WorkerReceipt g q vars false c (some (false,raw)) m) :
    reject w c m.regions = .returned (refusalReply w (fields w raw)) m.regions := by
  cases mask : w.errors with
  | none => simp [reject,refusalReply,mask]
  | some indices =>
    have ready : indices.mapM (fun i => i.elim (some 0) (C.Views.readWord c)) =
        some (indices.map fun i => i.elim 0 fun j => (fields w raw)[j-w.inputs.length]!) := by
      apply mapValues
      intro idx hit
      cases idx with
      | none => rfl
      | some i =>
        obtain ⟨s,decl,fresh,live⟩ := designated (errors.symm.trans mask) hit
        have lower : w.inputs.length ≤ i := by
          by_cases bound : i < w.inputs.length
          · obtain ⟨a,there,active,_⟩ := sig.input i _ (List.getElem?_eq_getElem bound)
            cases Option.some.inj (there.symm.trans decl)
            simp [fresh] at active
          · omega
        have inside := (List.getElem?_eq_some_iff.mp decl).1
        have size := sig.arity
        have fit : i-w.inputs.length < w.outputs.length := by omega
        have offset : w.inputs.length+(i-w.inputs.length) = i := by omega
        obtain ⟨a,there,_,ty,_⟩ := sig.output _ fit
        rw [offset] at there
        cases Option.some.inj (there.symm.trans decl)
        simpa [fields,fit,offset] using (received body decl ty live).2
    simp only [reject,refusalReply,mask,ready]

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
