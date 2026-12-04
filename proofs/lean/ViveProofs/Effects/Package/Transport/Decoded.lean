-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Transport.Import

/-! Every decoded ordinary slot has exactly its named source row.
    The reader consumes public functions and private finalizers in
    separate passes, with required schemes registered between them. -/
namespace ViveProofs.Effects.Package.Transport
open Vive.Surface.Package
open Lean (Json)
open Std (HashMap)
open Vive.Core.Result (bind_ok)
open Signatures.Loading (finalizers)
variable {k : String} {m out : Interface}

private theorem insert (h : m.insertMember g = .ok out) (slot : out.members[k]? = some f) :
    m.members[k]? = some f ∨ f = g := by
  obtain ⟨_,_,_,rfl⟩ := Signatures.Loading.inserted h
  simp only [HashMap.getElem?_insert] at slot
  split at slot <;> first | exact .inl slot | exact .inr (Option.some.inj slot).symm

def Via (m : Interface) (j : Json) (out : Interface) :=
  ∀ (k : String) f, out.members[k]? = some f → m.members[k]? = some f ∨ memberFrom j = .ok f

private theorem ordinary (pass : m.readMember j = .ok out) : Via m j out := by
  obtain ⟨g,load,add⟩ := bind_ok pass
  intro _ _ hit
  rcases insert add hit with old|rfl
  · exact .inl old
  · exact .inr load

private theorem hidden (pass : m.readFinalizer j = .ok out) : Via m j out := by
  obtain ⟨g,load,pass⟩ := bind_ok pass
  obtain ⟨_,add,eq⟩ := bind_ok pass
  cases eq
  intro _ _ hit
  rcases insert add hit with old|rfl
  · exact .inl old
  · exact .inr load

private theorem unchanged (pass : m.readRequired j = .ok out) : out.members = m.members := by
  obtain ⟨_,_,_,_,rfl⟩ := Signatures.required pass
  rfl

private theorem originRows {step : Interface → Json → Result Interface} {xs : Array Json} (run : xs.foldlM step m = .ok out)
    (rule : ∀ m j t, step m j = .ok t → Via m j t) (slot : out.members[k]? = some f) :
    m.members[k]? = some f ∨ ∃ j ∈ xs, memberFrom j = .ok f := by
  rw [←Array.foldlM_toList] at run
  simp only [←Array.mem_toList]
  generalize xs.toList = rows at *
  induction rows generalizing m with
  | nil => cases run; exact .inl slot
  | cons j js ih =>
    obtain ⟨_,read,rest⟩ := bind_ok run
    rcases ih rest with entered|⟨v,mem,val⟩
    · exact ((rule _ _ _ read) _ _ entered).imp_right (fun eq => ⟨j,.head _,eq⟩)
    · exact .inr ⟨v,.tail _ mem,val⟩

theorem decoded_member (load : Interface.fromApi doc = .ok m) (read : doc.getObjValAs? (Array Json) "functions" = .ok funcs)
    (slot : m.members[k]? = some f) : ∃ row ∈ funcs ++ finalizers doc, memberFrom row = .ok f := by
  obtain ⟨_,_,_,_,_,init,array_,members,_,requirements,hidden_⟩ := Signatures.Loading.read load
  cases Except.ok.inj (array_.symm.trans read)
  rcases originRows hidden_ (fun _ _ _ => hidden) slot with base|⟨j,mem,val⟩
  · rw [stable (p := fun x => x.members[k]? = some f) _ (by intro _ _ _ pass; dsimp only; rw [unchanged pass]) requirements] at base
    rcases originRows members (fun _ _ _ => ordinary) base with prior|⟨j,mem,val⟩
    · simp [(Signatures.Loading.initial init).2.1] at prior
    · exact ⟨j,Array.mem_append_left _ mem,val⟩
  · exact ⟨j,Array.mem_append_right _ mem,val⟩

end ViveProofs.Effects.Package.Transport
