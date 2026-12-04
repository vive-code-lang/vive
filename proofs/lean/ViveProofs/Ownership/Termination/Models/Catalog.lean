-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Models.Adapter
import ViveProofs.Libraries.Authored.Catalog.Projection

/-!
# Public results from the checked library catalog

A catalog contract may describe more returned positions than
the caller needs for its termination proof. Retaining a
typed prefix preserves the catalog’s existing semantics and
shares its checked worker for every input in the model.
-/
namespace ViveProofs.Ownership.Termination.Models
open Vive.Core Reference

open Library.Adapter (Call Implementation Layout)

/-- Each request in an accepted catalog contract has a finite ordinary run.
    That run excludes every infinite serial execution under any native oracle. -/
theorem catalog (rule : ViveProofs.Libraries.Authored.Rule) (checked : rule.guarantee.Proof rule.spec g q) (r : rule.Input) :
    let request := rule.guarantee.expectation (rule.spec r)
    ¬ ViveProofs.Divergence.Diverges g request.policy oracle ⟨Machine.frame q request.args,[],request.initial,h⟩ := by
  obtain ⟨_,_,_,_,⟨_,ran,_⟩,_⟩ := rule.guarantee.observes checked r
  exact ordinary ran

def Keeps (l : Layout) := l.success.head? = some (.output 0) ∧ l.refusal.head? = some (.output 0)

private theorem starts (call : Call) (h : ps.head? = some (Layout.Place.output 0)) :
    Library.Prefix #[call.out[0]!] (Layout.slots call ps) := by
  cases ps with
  | nil => contradiction
  | cons first tail => cases Option.some.inj h; simp [Library.Prefix,Layout.slots,Layout.select]

theorem Keeps.prefix_ (ok : Keeps l) (x : Call) : Library.Prefix #[x.out[0]!] (l.apply x).out := by
  simp only [Library.Adapter.Layout.apply]
  split
  · exact starts x ok.1
  · exact starts x ok.2

theorem prefixChain {a b c : Slots} (first : Library.Prefix a b) (rest : Library.Prefix b c) : Library.Prefix a c := by
  have small : a.size ≤ b.size := by
    have len := congrArg List.length first
    simp only [List.length_take,Array.length_toList] at len
    omega
  unfold Library.Prefix at *
  rw [←rest,List.take_take,Nat.min_eq_left small] at first
  exact first

def Covered (io : Interface) (spec : α → Call) :=
  ∀ vs policy m, ∃ r, (spec r).policy = policy ∧ (spec r).initial = m ∧ (spec r).args = encoded io.args vs ∧
    ∃ out, Library.Prefix (encoded (io.post (spec r).ok) out) (spec r).out

theorem Covered.serves {io : Interface} (covered : Covered io spec) (proof : Implementation spec g proc) :
    Serves g proc io := by
  intro values policy m
  obtain ⟨r,pol,mem,args,out,slots⟩ := covered values policy m
  obtain ⟨s,run,more⟩ := proof.executes r
  rw [pol,mem,args] at run
  exact ⟨_,_,out,_,s,run,prefixChain slots more⟩

def fromCatalog (io : Interface) (check : (g : Checked) → (q : CheckedProc) → Option (Implementation spec g q))
    (post : Covered io spec) : Entry :=
  ⟨io,fun g q => (check g q).map (fun proof => ⟨post.serves proof⟩)⟩

end ViveProofs.Ownership.Termination.Models
