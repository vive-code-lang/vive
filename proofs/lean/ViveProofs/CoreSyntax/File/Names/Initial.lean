-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Procedure

/-! A renamed nominal declaration retains a nominal head.
    Discovering a procedure or frame after the preliminary name
    substitution therefore identifies the original physical row. -/
namespace ViveProofs.CoreSyntax.File.Names
open Vive.Source (Declaration recordModifiers)
open Vive.Surface.Frame (TypeNames)

def Modifiers (pre : List String) :=
  pre ∈ [[],["private"],["mobile"],["sealed"],["private","mobile"],["sealed","mobile"]]

private def mobile (data_ : Bool × List String) :=
  let (priv,ws) := data_
  match ws with
  | "mobile"::rest => (priv,true,rest)
  | rest => (priv,false,rest)

theorem mods (ws : List String) (hit : recordModifiers ws = (v,mob,tail)) :
    ∃ pre, Modifiers pre ∧ ws = pre ++ tail := by
  change mobile _ = _ at hit
  split at hit
  · unfold mobile at hit
    dsimp only at hit
    split at hit <;> cases hit
    · exact ⟨["sealed","mobile"],by simp [Modifiers],by simp_all⟩
    · exact ⟨["sealed"],by simp [Modifiers],by simp_all⟩
  · unfold mobile at hit
    dsimp only at hit
    split at hit <;> cases hit
    · exact ⟨["private","mobile"],by simp [Modifiers],by simp_all⟩
    · exact ⟨["private"],by simp [Modifiers],by simp_all⟩
  · unfold mobile at hit
    dsimp only at hit
    split at hit <;> cases hit
    · exact ⟨["mobile"],by simp [Modifiers],by simp_all⟩
    · exact ⟨[],by simp [Modifiers],by simp_all⟩

def Nominal (d : Declaration) := ∃ v m kind name tail,
    recordModifiers d.header.words = (v,m,kind::name::tail) ∧ kind ∈ TypeNames.dataKinds

theorem nominal (hit : TypeNames.declared? d = some name) : Nominal d := by
  unfold TypeNames.declared? at hit
  split at hit
  · rename_i v m kind n tail form
    refine ⟨_,_,_,_,_,form,?_⟩
    cases same : TypeNames.dataKinds.contains kind
    · rw [same] at hit; cases hit
    · exact List.contains_iff_mem.mp same
  · cases hit

def headOf (ws : List String) :=
  (match ws with | "private" :: rest | "policy" :: rest => rest | xs => xs).head?

/-- Kinds unaffected by initial substitution of a type declaration. -/
def Stable (k : String) := k ∉ TypeNames.dataKinds ++ ["sealed","mobile","impl","dynamic","bind"]

private theorem nominal_words (before : Modifiers flags) (word : kind ∈ TypeNames.dataKinds)
    (expected : Stable k) :
    headOf (flags ++ kind :: tail) ≠ some k := by
  simp only [Modifiers,TypeNames.dataKinds,List.mem_cons,List.not_mem_nil,or_false] at before word
  rcases before with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases word with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [headOf] <;> intro eq <;> simp_all [Stable,TypeNames.dataKinds]

private theorem named_tail (layout : recordModifiers ws = (v,m,kind::name::args))
    (word : kind ∈ TypeNames.dataKinds) (expected : Stable k) :
    headOf (ws.take (ws.length-args.length-1) ++ rest) ≠ some k := by
  obtain ⟨pre,ok,rfl⟩ := mods _ layout
  have off : (pre ++ kind::name::args).length-args.length-1 = pre.length + 1 := by simp; omega
  rw [off,List.take_append]
  simp only [List.take_of_length_le (show pre.length ≤ pre.length + 1 by omega),Nat.add_sub_cancel_left,
    List.take_succ_cons,List.take_zero,List.append_assoc]
  exact nominal_words ok word expected

theorem stable_kind (env : TypeNames) (none_ : d.procedure = none) (expected : Stable k)
    (proc : (env.declaration d).words.head? = some k) :
    env.declaration d = d := by
  unfold TypeNames.declaration at proc ⊢
  simp only [Id.run,none_,pure_bind] at proc ⊢
  by_cases empty : env.isEmpty <;> simp only [empty,if_true,Bool.false_eq_true,if_false] at proc ⊢
  · rfl
  cases named : TypeNames.declared? d with
  | some n =>
    obtain ⟨v,m,ctor,base,args,layout,word⟩ := nominal named
    simp only [named,layout] at proc
    apply False.elim
    exact named_tail layout word expected proc
  | none =>
    simp only [named] at proc
    split at proc
    · change some "impl" = some k at proc; simp_all [Stable,TypeNames.dataKinds]
    · split at proc
      · change some "dynamic" = some k at proc; simp_all [Stable,TypeNames.dataKinds]
      · split at proc
        · change some "bind" = some k at proc; simp_all [Stable,TypeNames.dataKinds]
        · simp_all

theorem plain_kind (env : TypeNames) (none_ : d.procedure = none) (expected : k = "proc" ∨ k = "frame")
    (proc : (env.declaration d).words.head? = some k) : env.declaration d = d :=
  stable_kind env none_ (by rcases expected with rfl | rfl <;> simp [Stable,TypeNames.dataKinds]) proc

theorem plain_header (env : TypeNames) (none_ : d.procedure = none) (proc : ProcedureBlock (env.declaration d)) :
    env.declaration d = d :=
  plain_kind env none_ (.inl rfl) proc

end ViveProofs.CoreSyntax.File.Names
