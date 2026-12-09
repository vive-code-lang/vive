-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Providers.Catalog
import ViveProofs.Packages.Enumeration

/-! The checked C prototype inventory comes directly from the selected graph’s
    foreign declarations, callback targets, and attached storage providers. -/
namespace ViveProofs.Renderer.Objects.Providers
open Vive.Core Native

inductive Signature (g : Checked) (d : Proc) : List Foreign.Param → Prop
  | direct (plain : d.callback = none)
    (args : d.args.mapM (fun s => Foreign.checkedParam d s g.records) = .ok ps) : Signature g d ps
  | binding (refers : d.callback = some (n,ts)) (found : g.procedure n = .ok cb)
    (tail : (d.args.drop (max 1 d.callbackPrefix)).mapM (fun s => Foreign.checkedParam d s g.records) = .ok ps) :
    Signature g d (.callback ((cb.decl.args.drop (max 1 d.callbackPrefix)).map fun s => (s.ty,s.methodMode)) :: ps)

theorem signature_iff : providerParams g d = .ok ps ↔ Signature g d ps := by
  constructor
  · intro h
    unfold providerParams at h
    cases e : d.callback <;> rw [e] at h
    · exact .direct e h
    · rename_i arg
      obtain ⟨n,ts⟩ := arg
      obtain ⟨cb,lookup,h⟩ := Result.bind_ok h
      obtain ⟨tail,args,eq⟩ := Result.bind_ok h
      cases eq
      exact .binding e lookup args
  · intro sig
    cases sig with
    | direct plain args => rw [providerParams,plain]; exact args
    | binding refers found tail => simp only [providerParams,Proc.callbackWidth,refers,found,tail]; rfl

def Direct (g : Checked) (d : Proc) (r : Row) :=
  d.cCall?.any (·.function?.isSome) = false ∧ (Foreign.callbackBase? d).isSome = false ∧
  usesHeaderRead d = false ∧ d.nativeLeaf = some (.external r.1) ∧
  ∃ ps, Signature g d ps ∧ r.2 = Provider.ofCall d ps

theorem direct_iff : providerOf g q = .ok (some row) ↔ Direct g q.decl row := by
  obtain ⟨n,k⟩ := row
  simp only [providerOf,Direct,←signature_iff]
  cases q.decl.cCall?.any (·.function?.isSome) <;> cases (Foreign.callbackBase? q.decl).isSome <;>
    cases usesHeaderRead q.decl <;> simp only [Bool.or_true,Bool.or_false,Bool.false_eq_true, Bool.true_eq_false,
    ↓reduceIte, true_and, false_and, Except.ok.injEq, reduceCtorEq]
  cases q.decl.nativeLeaf with
  | none => simp
  | some leaf => cases leaf <;> cases providerParams g q.decl <;> simp [Except.map,eq_comm]

private theorem filtered {f : α → Result (Option β)} {xs : List α} (used : xs.filterMapM f = .ok ys) :
    y ∈ ys ↔ ∃ x ∈ xs, f x = .ok (some y) := by
  induction xs generalizing ys with
  | nil => cases used; simp
  | cons x xs ih =>
    rw [List.filterMapM_cons] at used
    obtain ⟨v,first,rest⟩ := Result.bind_ok used
    cases v with
    | none => simpa [first,or_and_right,exists_or] using ih rest
    | some head =>
      obtain ⟨tail,more,eq⟩ := Result.bind_ok rest
      cases eq
      simp [first,ih more,eq_comm,or_and_right,exists_or]

def Origin (g : Checked) (l : Layout) (r : Row) :=
  (∃ q ∈ g.procs, Direct g q.decl r) ∨
  (∃ name allocator, (name,allocator) ∈ l.allocators ∧
    (r = (allocator.allocate,.allocate) ∨ r = (allocator.release,.release))) ∨
  ∃ symbol arity, (symbol,arity) ∈ l.disposers ∧
    (match StorageProvider.worker? symbol with
    | some worker => (StorageProvider.cleanupSymbol worker, Provider.call (List.replicate arity .wordIn))
    | none => (symbol, Provider.dispose arity)) = r

theorem origins (ok : checkForeignSymbols l sym = .ok ps) : row ∈ ps ↔ Origin l.graph l.layout row := by
  obtain ⟨calls,read,c⟩ := checked ok
  rw [c.members,List.mem_append,filtered read,Layout.storageProviders,Packages.mem_eraseDups,List.mem_append,List.mem_flatMap,List.mem_map]
  simp only [Origin,direct_iff,Prod.exists,List.mem_cons,List.not_mem_nil,or_false]
  rfl

end ViveProofs.Renderer.Objects.Providers
