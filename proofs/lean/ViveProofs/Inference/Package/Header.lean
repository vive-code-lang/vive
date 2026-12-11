-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Collect
import ViveProofs.Inference.Templates.Lexical.Collect

/-! A required package source payload contains one public definition,
    with a single numeric binder and fixed intrinsic Bool positions.
    The lexical binder takes precedence even if it is called Bool. -/

namespace ViveProofs.Inference.Package

open Vive.Surface Vive.Surface.Elaboration

open Vive.Surface.Package (singleton? schemeForm schemeSlot schemeHeader isolatedScheme)
open Templates (Allowed Form Visible)

def Slot (b : Token) (ref : Option TypeRef) := Allowed (fun n => n = "Bool" ∨ n = "bool") b.text ref

def Contract (d : Decl) (fn : FunctionDecl) (b : Token) :=
  d.value = .function fn ∧ d.isPublic = true ∧ Form fn b ∧ fn.exits = #[] ∧ Slot b fn.result ∧
    ∀ p ∈ fn.params, p.mode = .value ∧ Slot b p.type

def Header (src : ParsedModule) (d : Decl) :=
  src.imports = #[] ∧ src.declarations = #[d] ∧ ∃ fn b, Contract d fn b

theorem slot_iff (b : Token) (ref : Option TypeRef) : schemeSlot b ref = true ↔ Slot b ref := by
  cases ref with
  | none => simp [schemeSlot, Slot, Allowed]
  | some r => cases r <;> simp [schemeSlot, Slot, Allowed, Intrinsic.boolean]

private theorem body_iff (body : FunctionBody) :
    (body matches .statements _) = true ↔ ∃ xs, body = .statements xs := by cases body <;> simp

private theorem parameters (fn : FunctionDecl) (b : Token) :
    fn.params.all (fun p => p.mode == .value && schemeSlot b p.type) = true ↔
      ∀ p ∈ fn.params, p.mode = .value ∧ Slot b p.type := by
  simp only [← Array.all_toList,List.all_eq_true,Array.mem_toList,Bool.and_eq_true,beq_iff_eq,slot_iff]

theorem singleton_iff (xs : Array α) (x : α) : singleton? xs = some x ↔ xs = #[x] := by
  by_cases h : xs.size = 1
  · obtain ⟨y,rfl⟩ := Array.size_eq_one_iff.mp h
    simp [singleton?]
  · have ne : xs ≠ #[x] := by rintro rfl; simp at h
    simp [singleton?,h,ne]

private theorem header_eval (path : String) (src : ParsedModule) (d : Decl)
    (noImports : src.imports = #[]) (one : src.declarations = #[d])
    (value : d.value = .function fn) (binder : fn.typeParameters = #[b]) (out : Decl) :
    schemeHeader path src = .ok out ↔ Contract d fn b ∧ d = out := by
  have form : schemeForm d fn b = true ↔ Contract d fn b := by
    simp only [Contract,Form,schemeForm,parameters,Bool.and_eq_true,body_iff,slot_iff,Array.isEmpty_iff,
      Option.isNone_iff_eq_none,value,binder,true_and]
    cases fn.body <;> simp [and_comm,and_assoc,and_left_comm]
  rw [← form]
  by_cases h : schemeForm d fn b <;>
    simp [schemeHeader,noImports,(singleton_iff ..).mpr one,value,(singleton_iff ..).mpr binder,
      h,pure,Except.pure,Bind.bind,Except.bind]

theorem header_iff (path : String) (src : ParsedModule) (d : Decl) :
    schemeHeader path src = .ok d ↔ Header src d := by
  constructor
  · intro h
    have read := h
    unfold schemeHeader at read
    simp only [Array.isEmpty_iff] at read
    split at read
    · rename_i no
      rw [Array.isEmpty_iff] at no
      simp only [pure_bind] at read
      split at read
      · rename_i decl one
        rw [singleton_iff] at one
        split at read
        · rename_i fn value
          split at read
          · rename_i b binder
            rw [singleton_iff] at binder
            obtain ⟨valid,rfl⟩ := (header_eval _ _ _ no one value binder _).mp h
            exact ⟨no,one,_,_,valid⟩
          · cases read
        · cases read
      · cases read
    · cases read
  · rintro ⟨empty,one,fn,b,contract⟩
    exact (header_eval _ _ _ empty one contract.1 contract.2.2.1.1 _).mpr ⟨contract,rfl⟩

theorem isolated_iff (src : ParsedModule) (d : Decl) : Header (isolatedScheme src d) d ↔ ∃ fn b, Contract d fn b := by
  simp [Header,isolatedScheme]

theorem Contract.candidate (h : Contract d fn b) : Templates.candidate d = some (fn,b) :=
  (Templates.candidate_iff ..).mpr ⟨h.1,by simp [h.2.2.1.1]⟩

theorem Contract.valid (h : Contract d fn b) (pub : Visible) : Templates.Valid {} pub d fn b := by
  have intrinsic {ref} (s : Slot b ref) : Allowed (Templates.Intrinsic {}) b.text ref := by
    obtain ⟨n,eq,slot⟩ := s
    exact ⟨n,eq,slot.imp_right (fun name => ⟨name,by simp [TypeEnv.declared]⟩)⟩
  refine ⟨h.2.2.1,intrinsic h.2.2.2.2.1,?_⟩
  intro p mem
  have pos := h.2.2.2.2.2 p mem
  obtain ⟨n,eq,slot⟩ := intrinsic pos.2
  exact ⟨pos.1,n,eq,slot.imp_right (fun x => ⟨.inl x.type,fun _ => .inl (by simp [TypeEnv.declared])⟩)⟩

theorem Contract.table (h : Contract d fn b) (one : src.declarations = #[d]) (path : String) :
    Templates.schemes {} #[(path,src)] = ({} : Templates.Table).insert d.name.text (Templates.plan {} path d fn b) := by
  simp [Templates.schemes,one,Templates.group,Templates.add,Templates.described,h.candidate]

end ViveProofs.Inference.Package
