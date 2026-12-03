-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Transport.Member
import ViveProofs.Signatures.Loading
import ViveProofs.Signatures.Required

/-! The ordinary members of a successfully imported header are exactly
    the decoded function rows. Required templates preserve the table;
    private finalizers add only hidden keys. -/
namespace ViveProofs.Effects.Package.Transport
open Vive.Surface.Package
open Vive.Core.Result (bind_ok)
open Std (HashMap)

def Stored (m : Interface) (f : Member) :=
  m.members[f.name.text]? = some f ∧ f.name.text ∈ m.order ∧ f.name.text ∉ m.privateFinalizers

private theorem one {m : Interface} (empty : m.privateFinalizers = #[]) (ok : m.readMember j = .ok out) :
    out.privateFinalizers = #[] ∧ (∃ g, memberFrom j = .ok g) ∧ ∀ f, Stored out f ↔ Stored m f ∨ memberFrom j = .ok f := by
  obtain ⟨g,read,add⟩ := bind_ok ok
  obtain ⟨absent,_,_,rfl⟩ := Signatures.Loading.inserted add
  refine ⟨empty,⟨g,read⟩,?_⟩
  intro f
  change memberFrom j = .ok g at read
  by_cases eq : g.name.text = f.name.text
  · rw [eq] at absent
    simp [Stored,empty,eq,read,absent]
  · have ne : g ≠ f := by rintro rfl; exact eq rfl
    simp [Stored,HashMap.getElem?_insert,eq,Ne.symm eq,empty,read,ne]

private theorem scheme {m : Interface} (ok : m.readRequired j = .ok out) : Stored out f ↔ Stored m f := by
  obtain ⟨_,_,_,_,rfl⟩ := Signatures.required ok
  rfl

private theorem finalizer {m : Interface} (ok : m.readFinalizer j = .ok out) : Stored out f ↔ Stored m f := by
  unfold Interface.readFinalizer at ok
  obtain ⟨g,_,ok⟩ := bind_ok ok
  obtain ⟨_,add,ok⟩ := bind_ok ok
  obtain ⟨absent,_,_,rfl⟩ := Signatures.Loading.inserted add
  cases Except.ok.inj ok
  by_cases eq : g.name.text = f.name.text
  · rw [eq] at absent
    simp [Stored,eq,absent]
  · simp [Stored,HashMap.getElem?_insert,eq,Ne.symm eq]

private theorem stable {p : Interface → Prop} (step : Interface → Lean.Json → Result Interface)
    (same : ∀ {j a b}, step a j = .ok b → (p b ↔ p a))
    {xs : Array Lean.Json} (run : xs.foldlM step a = .ok b) : p b ↔ p a := by
  rw [←Array.foldlM_toList] at run
  generalize xs.toList = items at run
  induction items generalizing a with
  | nil => cases run; rfl
  | cons x xs ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨_,read,run⟩ := bind_ok run
    exact (ih run).trans (same read)

private theorem scan {xs : Array Lean.Json} (run : xs.foldlM Interface.readMember m = .ok out)
    (empty : m.privateFinalizers = #[]) :
    (∀ j ∈ xs, ∃ g, memberFrom j = .ok g) ∧ (∀ f, Stored out f ↔ Stored m f ∨ ∃ j ∈ xs, memberFrom j = .ok f) := by
  rw [←Array.foldlM_toList] at run
  simp only [←Array.mem_toList]
  generalize xs.toList = items at *
  induction items generalizing m with
  | nil => cases run; simp
  | cons x xs ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨_,read,run⟩ := bind_ok run
    obtain ⟨none_,first,step⟩ := one empty read
    obtain ⟨rest,all⟩ := ih none_ run
    refine ⟨List.forall_mem_cons.mpr ⟨first,rest⟩,?_⟩
    intro f
    rw [all,step]
    simp [or_assoc]

structure LoadedRows (xs : Array Lean.Json) (m : Interface) : Prop where
  parses : ∀ j ∈ xs, ∃ f, memberFrom j = .ok f
  members : ∀ f, Stored m f ↔ ∃ j ∈ xs, memberFrom j = .ok f

theorem loaded_rows (pass : Interface.fromApi doc = .ok m)
    (array_ : doc.getObjValAs? (Array Lean.Json) "functions" = .ok xs) : LoadedRows xs m := by
  obtain ⟨_,_,_,_,_,init,read,ordinary,_,defs,final⟩ := Signatures.Loading.read pass
  cases Except.ok.inj (array_.symm.trans read)
  obtain ⟨_,base,_,empty⟩ := Signatures.Loading.initial init
  obtain ⟨parse,stored⟩ := scan ordinary empty
  refine ⟨parse,?_⟩
  intro f
  rw [stable (p := fun m => Stored m f) _ finalizer final,stable (p := fun m => Stored m f) _ scheme defs,stored]
  simp [Stored,base]

open Signatures.Loading (Address)

private theorem served {m : Interface} (run : m.readMember j = .ok out) : Address doc out ↔ Address doc m := by
  obtain ⟨_,_,put⟩ := bind_ok run
  obtain ⟨_,_,_,rfl⟩ := Signatures.Loading.inserted put
  rfl

private theorem typed {m : Interface} (run : m.readRequired j = .ok out) : Address doc out ↔ Address doc m := by
  obtain ⟨_,_,_,_,rfl⟩ := Signatures.required run
  rfl

private theorem finalized {m : Interface} (run : m.readFinalizer j = .ok out) : Address doc out ↔ Address doc m := by
  unfold Interface.readFinalizer at run
  obtain ⟨_,_,run⟩ := bind_ok run
  obtain ⟨_,put,run⟩ := bind_ok run
  obtain ⟨_,_,_,rfl⟩ := Signatures.Loading.inserted put
  cases run
  rfl

theorem loaded_address (pass : Interface.fromApi doc = .ok m) : Address doc m := by
  obtain ⟨_,_,_,_,_,init,_,functions,_,defs,final⟩ := Signatures.Loading.read pass
  rw [stable (p := Address doc) _ finalized final,stable (p := Address doc) _ typed defs,stable (p := Address doc) _ served functions]
  exact (Signatures.Loading.initial init).1

end ViveProofs.Effects.Package.Transport
