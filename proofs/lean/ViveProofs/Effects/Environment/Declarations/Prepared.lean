-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Environment.Declarations.Roles
import ViveProofs.Effects.Environment.Declarations.Loans
import ViveProofs.Effects.Frontend
import ViveProofs.Effects.Generation.Prepared

/-! In a provider-free admission the compiler obtains the value
    tables directly from the linked units. Generated signatures
    and inferred grants are stored in the callable registry. -/
namespace ViveProofs.Effects.Environment.Declarations
open Vive.Surface
open Vive.Core.Result (bind_ok)

theorem entering_source (h : Starts us imports none ext #[] e) : Elaboration.environment us imports = .ok e := by
  obtain ⟨base,native,plans,seed,prepare,enter⟩ := h
  unfold Provider.prepareModule at prepare
  repeat' obtain ⟨_,_,prepare⟩ := bind_ok prepare
  cases Except.ok.inj prepare
  have read : Ownership.Signatures.imported base #[] = .ok base := by
    simp [Ownership.Signatures.imported]; rfl
  rw [read] at enter
  cases Except.ok.inj enter
  exact seed

theorem post (pass : Elaboration.checkPrepared units env ext pub = .ok m) : erase m.types = erase env := by
  rw [(Generation.check_prepared pass).2]
  change erase (m.functions.foldl Elaboration.installSignature env) = _
  have keep_ (t : TypeEnv) (fn : CheckedFunction) : erase (Elaboration.installSignature t fn) = erase t := by
    unfold Elaboration.installSignature
    split <;> rfl
  rw [←Array.foldl_toList]
  generalize m.functions.toList = xs
  clear pass
  induction xs generalizing env with
  | nil => rfl
  | cons _ _ ih => rw [List.foldl_cons,ih,keep_]

theorem grants (pass : Vive.Surface.Effects.check m pub = .ok out) : erase out.types = erase m.types := by
  rw [(check_success.mp pass).2]
  rfl

theorem checked (h : Phases units ext pub env raw marked out) (clear : env.residents = {}) : erase out.types = erase env := by
  have one := (grants h.checked).trans (post h.prepared)
  have free : marked.types.residents = {} := (congrArg TypeEnv.residents one).trans clear
  rcases h.owners with rfl|⟨state,done_,kept⟩
  · exact one
  rw [kept,unresolved done_ free]
  exact one

theorem ordinary (ok : Frontend.admit graph none opts = .ok front) (source : front.operations = none) :
    ∃ env raw marked, Phases front.linked.units {} front.linked.publicDeclarations env raw marked front.checked ∧
      compute {} (groups front.linked.units) = .ok (erase env) ∧ erase front.checked.types = erase env ∧ front.checked.types.residentInputs = {} := by
  obtain ⟨flag,one,receipt⟩ := (invocation ok source).run
  obtain ⟨env,raw,marked,start,ph⟩ := pipeline_phases receipt
  have state := environment (entering_source start)
  change compute {} (groups front.linked.units) = .ok (erase env) at state
  have same := fixed state
  have clear : env.residents = {} := congrArg Prod.fst same
  have types := checked ph clear
  exact ⟨env,raw,marked,ph,state,types,(congrArg TypeEnv.residentInputs types).trans (congrArg Prod.snd same)⟩

end ViveProofs.Effects.Environment.Declarations
