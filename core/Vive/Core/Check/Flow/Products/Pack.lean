-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Products.Pairs

/-! A successful source pack leaves the named parents live outside the
    payload, ties every borrowed field to the declared descriptor,
    and checks the precise parent of every nested position. -/
namespace Vive.Core.Check.Flow.Product
open Typing (Env Roots)
open Result

open Typing (Holds fields_own)
variable {c : TransferScope} {g : Env} {s : Live} {i : Nat} {ids : List Nat}

def Kept (s : Live) (ids : List Nat) (i : Nat) := Holds s i true ∧ i ∉ ids

theorem live {u : Unit} (h : requireState d s i true = .ok u) : Holds s i true := by
  have has := requireState_iff.mp h
  cases eq : s[i]? <;> simp only [getElem!_def,eq] at has
  · contradiction
  rename_i elem
  exact ⟨_,eq,by cases elem <;> first | contradiction | rfl⟩

theorem kept (h : Holds (ids.foldl (fun a j => mark a j false) s) i true) : Kept s ids i := by
  induction ids generalizing s with
  | nil => exact ⟨h,by simp⟩
  | cons j js ih =>
    obtain ⟨⟨v,slot,occ⟩,outside⟩ := ih h
    have ne : j ≠ i := by
      rintro rfl
      have inside : j < s.size := by simpa [mark] using (Array.getElem?_eq_some_iff.mp slot).1
      simp [mark,inside] at slot
      cases slot; contradiction
    have here : s[i]? = some v := by simpa [mark,ne] using slot
    exact ⟨⟨v,here,occ⟩,by simp [Ne.symm ne,outside]⟩

def moved (s : Live) (dst : Nat) (ids : List Nat) := ids.foldl (fun a j => mark a j false) (mark s dst false)

theorem survives {u : Unit} (h : requireState d (moved s dst ids) i true = .ok u) : Kept s ids i := by
  have ready := kept (ids := dst::ids) (s := s) (live h)
  exact ⟨ready.1,fun hit => ready.2 (.tail _ hit)⟩

def Locked (s : Live) (bindings : List (Nat × Nat)) :=
  ∀ b ∈ bindings, s[b.1]? = some (.borrowed b.2)

private theorem locks {bindings : List (Nat × Nat)} {u : Unit}
    (checked : (forIn bindings () (fun x _ => do
      ScopedRecords.checkSource s[x.1]! x.2
      pure (ForInStep.yield ()))) = .ok u) : Locked s bindings := by
  refine each (p:=fun x : Nat × Nat => s[x.1]? = some (.borrowed x.2)) checked ?_
  rintro ⟨i,j⟩ _ _ h
  obtain ⟨_,source,done⟩ := bind_ok h
  cases done
  exact ⟨⟨_,rfl⟩,state (ScopedRecords.checkSource_ok.mp source)⟩

def Parts (c : TransferScope) (s : Live) (dst : Nat) (ids : List Nat) : Roots → Prop
  | .product left right => Kept s ids right ∧ ∃ bindings, pairedMembers c.program c.decl dst left right ids = .ok bindings ∧ Locked s bindings
  | roots => checkPayloads c s roots.first ids "record" = .ok () ∧
      ∃ bindings, nestedPositions c.program c.decl s dst roots.first ids = .ok bindings ∧ Locked s bindings

def Mutable (c : TransferScope) (s : Live) (dst : Nat) (ids : List Nat) (root : Nat) :=
  (c.slot dst).ty.scopeRoot? c.program.records = some .mutbytes →
    (partition c.slot dst ids ∧ (s[dst]! matches .partitioned ..)) ∨
      ScopedRecords.canPackMutable (moved s dst ids) c.slot dst root

private theorem guarded {bad : Bool} {body : Result α} (out : (if bad then .error why else body) = .ok x) :
    bad = false ∧ body = .ok x := by
  cases bad
  · exact ⟨rfl,out⟩
  · contradiction

private theorem mutable_ok {dst : Nat} (ok : (!(partition c.slot dst ids && (s[dst]! matches .partitioned ..)) &&
    (c.slot dst).ty.scopeRoot? c.program.records == some .mutbytes &&
    !ScopedRecords.canPackMutable (moved s dst ids) c.slot dst root) = false) : Mutable c s dst ids root := by
  intro byte
  by_cases yes : partition c.slot dst ids ∧ (s[dst]! matches .partitioned ..)
  · exact .inl yes
  have no := Bool.eq_false_iff.mpr (fun e => yes (Bool.and_eq_true_iff.mp e))
  right
  simpa [byte,no] using ok

private theorem validated {condition : Bool} {left right : Result Unit} {body : Result α}
    (h : (if condition then left >>= fun _ => body else right >>= fun _ => body) = .ok x) : body = .ok x := by
  split at h <;> obtain ⟨_,_,h⟩ := bind_ok h <;> exact h

theorem source_pack (named : (c.slot dst).origins = some ns)
    (ran : transfer c pc held s (.pack dst ids) = .ok out) :
    ∃ roots, declaredLoan c.decl ns = .ok roots ∧ Kept s ids roots.first ∧ Mutable c s dst ids roots.first ∧ Parts c s dst ids roots := by
  dsimp only [transfer] at ran
  obtain ⟨_,action,_⟩ := bind_ok ran
  split at action
  case' isTrue => have action := validated action
  case' isFalse => obtain ⟨_,_,action⟩ := bind_ok action
  all_goals
    obtain ⟨_,_,action⟩ := bind_ok action
    rw [named] at action
    obtain ⟨roots,decl,action⟩ := bind_ok action
    obtain ⟨_,active,action⟩ := bind_ok action
    obtain ⟨allowed,action⟩ := guarded action
    refine ⟨roots,decl,survives active,mutable_ok allowed,?_⟩
    cases roots <;> simp only [pure_bind,LoanOrigin.first] at action
  all_goals
    obtain ⟨_,pre,action⟩ := bind_ok action
    obtain ⟨roles,made,action⟩ := bind_ok action
    obtain ⟨_,checked,_⟩ := bind_ok action
    first | exact ⟨survives pre,roles,made,locks checked⟩ | exact ⟨pre,roles,made,locks checked⟩

theorem Matched.packProduct (h : Matched c g) (schema : Schema g)
    (types : Typing.HasOperands g (.pack dst ids)) (ran : transfer c pc held s (.pack dst ids) = .ok out) :
    Typing.Product g s dst ids true := by
  intro src member
  have same := Option.mem_toList.mp member
  obtain ⟨ns,raw⟩ := h.namedAt member
  obtain ⟨roots,issued,first_,_,parts⟩ := source_pack raw ran
  have actual := h.named dst _ _ raw issued
  cases Option.some.inj (same.symm.trans actual)
  have bounds := Bounded.pack types
  have payload := types.1.2
  rcases schema.root_shape bounds.1 (fields_own payload) actual with ⟨a,rfl⟩ | ⟨a,b,rfl⟩
  · obtain ⟨read,bindings,built,checked⟩ := parts
    refine ⟨?_,by simp,?_⟩
    · simpa [LoanOrigin.roots,LoanOrigin.first,Kept] using first_
    rintro ⟨i,ix⟩ hit
    dsimp only
    split
    · rename_i loan
      exact fun _ => h.payloads read (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hit)) loan
    rename_i loan
    intro named
    obtain ⟨j,key,scope,pos⟩ := h.nested built hit (Bool.eq_false_iff.mpr loan) named
    exact ⟨pos,fun _ => by rw [scope]; exact checked _ key⟩
  obtain ⟨other,bindings,built,checked⟩ := parts
  refine ⟨?_,by simp,?_⟩
  · simpa [LoanOrigin.roots,LoanOrigin.first,Kept] using And.intro first_ other
  rintro ⟨i,ix⟩ hit
  have child := bounds.2 i (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hit))
  obtain ⟨loan,part⟩ := h.pair (s := s) schema bounds.1 child payload hit built
  simp only [loan,Bool.false_eq_true,↓reduceIte]
  intro named
  obtain ⟨j,key,scope,pos⟩ := part named
  exact ⟨pos,fun _ => by rw [scope]; exact checked _ key⟩

end Vive.Core.Check.Flow.Product
