-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Publication

/-! Each signature installed at a ground function's key carries
    a legal mask when its same-named declarations do. The proof
    includes declaration lists with more than one matching key. -/
namespace ViveProofs.Effects.Environment
open Vive.Surface
open Elaboration (installSignature)
open Std (HashMap)
variable {n : String}

def Annotation (d : Decl) := ∃ f, d.value = .function f ∧ Mask (mask f.effects)

def Entries (n : String) (xs : List CheckedFunction) := ∀ f ∈ xs, f.decl.name.text = n → Annotation f.decl

def Registered (env : TypeEnv) (n : String) := ∃ sig, env.signatures[n]? = some sig ∧ Mask sig.effects

private theorem installed (d : Annotation row.decl) : Registered (installSignature env row) row.decl.name.text := by
  obtain ⟨f,val,legal⟩ := d
  simp [Registered,installSignature,val]
  exact legal

private theorem retain (old : Registered env n) (apart : row.decl.name.text ≠ n) : Registered (installSignature env row) n := by
  unfold installSignature
  split <;> simpa [Registered,HashMap.getElem?_insert,apart] using old

private theorem applyRows (rows : List CheckedFunction) (marks : Entries n rows)
    (initial : Registered env n ∨ ∃ r ∈ rows, r.decl.name.text = n) : Registered (rows.foldl installSignature env) n := by
  induction rows generalizing env with
  | nil => simpa using initial
  | cons x xs ih =>
    apply ih (fun _ mem => marks _ (.tail _ mem))
    by_cases eq : x.decl.name.text = n
    · exact .inl (eq ▸ installed (marks _ (.head _) eq))
    rcases initial with old|⟨r,mem,key_⟩
    · exact .inl (retain old eq)
    rcases List.mem_cons.mp mem with rfl | hit
    · exact (eq key_).elim
    · exact .inr ⟨r,hit,key_⟩

theorem Registered.update (before : Registered raw.types n) (ok : Vive.Surface.Effects.check raw pub = .ok done_) :
    Registered done_.types n := by
  obtain ⟨sig,hit,shape⟩ := before
  rw [Registered,signatures ok n,hit]
  refine ⟨updated raw n sig,rfl,?_⟩
  unfold updated
  split
  · exact .inr rfl
  · exact shape

theorem active (read : Admits us ext pub m) (found : f ∈ m.functions) (name : f.decl.name.text = n)
    (valid : Entries n m.functions.toList) : Registered m.types n := by
  obtain ⟨env,raw,_,prep,checked,_,view⟩ := read
  have same := (admitted_bodies checked).trans view.bodies
  obtain ⟨src,seen,equal_⟩ := same.symm.member found
  have exists_ : ∃ r ∈ raw.functions.toList, r.decl.name.text = n :=
    ⟨src,Array.mem_toList.mpr seen,by rw [(body_fields equal_).1,name]⟩
  have marks : Entries n raw.functions.toList := by
    intro row mem eq
    obtain ⟨g,hit,info⟩ := same.member (Array.mem_toList.mp mem)
    rw [←(body_fields info).1] at eq ⊢
    exact valid _ (Array.mem_toList.mpr hit) eq
  have old : Registered raw.types n := by
    rw [(Generation.check_prepared prep).2]
    change Registered (raw.functions.foldl installSignature env) n
    rw [←Array.foldl_toList]
    exact applyRows _ marks (.inr exists_)
  unfold Registered
  rw [←view.signatures]
  exact old.update checked

end ViveProofs.Effects.Environment
