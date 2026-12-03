-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Headers.Header

/-! Member registration flattens the module and declaration orders.
    A coherent registry assigns a symbol to one module and name, so
    every write under that symbol has the same resolved signature. -/
namespace ViveProofs.Effects.Package.Headers
open Vive.Surface Vive.Surface.Package
open Physical (Listing symbol listing imports)
open Std (HashMap)
open Vive.Core.Result (bind_ok)

def insert (s : Scope) (state : TypeEnv) (item : Listing) := addSignature s item.1 state item.2

def shape (s : Scope) (item : Listing) := resolvedSignature s item.1 item.1.members[item.2]!

theorem write (ok : insert s e row = .ok out) : ∃ fn, shape s row = .ok fn ∧
    out.signatures = e.signatures.insert (symbol row) fn := by
  unfold insert addSignature at ok
  obtain ⟨fn,read,ok⟩ := bind_ok ok
  refine ⟨fn,read,?_⟩
  dsimp only at ok
  repeat' first | split at ok | obtain ⟨_,_,ok⟩ := bind_ok ok
  all_goals cases ok; rfl

private theorem flat {α : Type} (ls : List α) (rows : α → List Listing) (e : TypeEnv) :
    (ls.flatMap rows).foldlM (insert s) e = ls.foldlM (fun state x => (rows x).foldlM (insert s) state) e := by
  induction ls generalizing e with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,List.foldlM_append,List.foldlM_cons,ih]

theorem stages (run : addSignatures s e = .ok out) : ∃ start, (imports s).foldlM (insert s) start = .ok out := by
  unfold addSignatures at run
  obtain ⟨base,_,done_⟩ := bind_ok run
  refine ⟨base,?_⟩
  rw [HashMap.foldM_eq_foldlM_toList] at done_
  rw [imports,flat]
  simpa only [listing,List.foldlM_map,insert,Array.foldlM_toList] using done_

def Stores (s : Scope) (e : TypeEnv) (a : Listing) := ∃ fn, shape s a = .ok fn ∧ e.signatures[symbol a]? = some fn

private theorem stores (coh : Coherent s) (row_ : row ∈ imports s) (run : (xs : List Listing).foldlM (insert s) a = .ok out)
    (all_ : ∀ x ∈ xs, x ∈ imports s) (want : row ∈ xs ∨ Stores s a row) : Stores s out row := by
  induction xs generalizing a with
  | nil =>
    cases run
    exact want.resolve_left (by simp)
  | cons x xs ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨next,act,run⟩ := bind_ok run
    apply ih run (fun r mem => all_ r (.tail _ mem))
    obtain ⟨fn,read,write_⟩ := write act
    by_cases same : symbol x = symbol row
    · cases Physical.symbol_inj coh (all_ x (.head _)) row_ same
      exact .inr ⟨fn,read,by simp [write_]⟩
    rcases want with mem | ⟨f,src,hit⟩
    · exact .inl ((List.mem_cons.mp mem).resolve_left (fun h => same (congrArg symbol h.symm)))
    · exact .inr ⟨f,src,by simp [write_,HashMap.getElem?_insert,same,hit]⟩

theorem stored (coh : Coherent s) (ok : addSignatures s e = .ok out) (mem : row ∈ imports s) : Stores s out row := by
  obtain ⟨e,run⟩ := stages ok
  exact stores coh mem run (fun _ => id) (.inl mem)

theorem registered (ok : ImportedTypes.load s = .ok out) : ∃ env, addSignatures s env = .ok out.env := by
  unfold ImportedTypes.load at ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨_,made,ok⟩ := bind_ok ok
  cases ok
  exact ⟨_,made⟩

theorem loaded (ok : ImportedTypes.load s = .ok out) (coh : Coherent s) (owner : Known s m)
    (order : n ∈ m.order) (member : m.members[n]? = some f) :
    ∃ ty, resolvedSignature s m f = .ok ty ∧ out.env.signatures[memberName m.package m.name n]? = some ty := by
  obtain ⟨_,done_⟩ := registered ok
  obtain ⟨ty,val,hit⟩ := stored coh done_ (Physical.imported_iff.mpr ⟨⟨_,owner⟩,order⟩)
  exact ⟨ty,by simpa [shape,HashMap.getElem!_eq_getD_default,HashMap.getD_eq_getD_getElem?,member] using val,hit⟩

theorem lookup_iff (ok : ImportedTypes.load s = .ok out) (coh : Coherent s) (owner : Known s m)
    (order : n ∈ m.order) (member : m.members[n]? = some f) :
    out.env.signatures[memberName m.package m.name n]? = some ty ↔ Header s m f ty := by
  obtain ⟨_,val,hit⟩ := loaded ok coh owner order member
  rw [hit,←resolved_iff,val]
  simp

end ViveProofs.Effects.Package.Headers
