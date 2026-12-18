-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Reselection.Plan
import ViveProofs.Packages.Publication

/-! The same reachable grants yield identical object authority vectors.
    An existing archive may carry its grants in discovery order. -/
namespace ViveProofs.Packages
open Vive.Core Vive.Compiler.Package

namespace Grants

private theorem normalized (a : LinkedWorker) (same : ∀ k, k ∈ names ↔ k ∈ a.grants) :
    canonicalGrants {a with grants := names} = canonicalGrants a := by
  have eq := (ordered_iff _ _).mpr same
  unfold canonicalGrants
  simp only [eq]

def replace (q : Member) (names : List String) := {q with abi := {q.abi with grants := names}}

/-- Repeated package contributions with equivalent grants merge
    identically, including previously published unsorted vectors. -/
theorem legacy (q other : Member) (same : ∀ k, k ∈ names ↔ k ∈ other.abi.grants) :
    q.merge (replace other names) = q.merge other := by
  unfold Member.merge replace
  simp only [normalized _ same]

/-- A legacy first member retains its own vector and accepts the
    same body and effects from a matching later contribution. -/
theorem legacy_first (q other : Member) (same : ∀ k, k ∈ names ↔ k ∈ q.abi.grants) :
    (replace q names).merge other = (q.merge other).map (fun m => replace m names) := by
  unfold Member.merge replace
  simp only [normalized _ same]
  repeat' first | rfl | split

end Grants

theorem Publication.ABI.equal_grants (left : Publication.ABI p g n q a) (right : Publication.ABI t h m s b) :
    a.grants = b.grants ↔ ∀ k, Grants.Requires (callbackGraph g) n k ↔ Grants.Requires (callbackGraph h) m k := by
  constructor
  · intro eq k; rw [←left.grants,←right.grants,eq]
  · exact fun h => left.ordered.equal right.ordered (by simpa only [left.grants,right.grants] using h)

namespace Reselection

theorem Import.grants_eq (left : Import p x a sym name abi) (right : Import p y b key name other)
    (sep : SeparateCleanup p) :
    abi.grants = other.grants :=
  left.ordered.equal right.ordered (fun k => (left.grants sep k).trans (right.grants sep k).symm)

private theorem identity (left : Binding p x key n q) (right : Binding p y key m r) : n = m ∧ q = r := by
  have eq := (Symbol.exact_iff.mp (left.2.2.symm.trans right.2.2)).2.1
  change n = m at eq
  cases eq
  exact ⟨rfl,Except.ok.inj (left.2.1.symm.trans right.2.1)⟩

theorem Facts.equal_grants (left : Facts p x c key n q old) (right : Facts p y d key m r new)
    (sep : SeparateCleanup p) (read : old.body.decl.nativeLeaf = some (.linked a)) (got : new.body.decl.nativeLeaf = some (.linked b)) :
    a.grants = b.grants := by
  obtain ⟨rfl,rfl⟩ := identity left.source right.source
  cases value : suppliedLeaf p.records q.decl with
  | none =>
    obtain ⟨_,old,first⟩ := left.imported value
    obtain ⟨_,new,second⟩ := right.imported value
    cases NativeLeaf.linked.inj (Option.some.inj (old.symm.trans read))
    cases NativeLeaf.linked.inj (Option.some.inj (new.symm.trans got))
    exact first.grants_eq second sep
  | some leaf =>
    have old := left.provided (by rw [value]; rfl)
    have new := right.provided (by rw [value]; rfl)
    rw [old] at read
    rw [new] at got
    cases NativeLeaf.linked.inj (Option.some.inj (read.symm.trans got))
    rfl

/-- In any two plans reusing the same source-built library, the
    required feature mask of a shared boundary agrees. Host authority
    agrees when authored cleanup names are separate from worker symbols. -/
theorem stable_boundary {left right : LinkRequest} (history : Resolution.Grounded inputs units)
    (first : left.compile units = .ok x) (lp : x.specialized = false)
    (next : right.compile units = .ok y) (rp : y.specialized = false)
    (mx : (n,a) ∈ x.facts) (my : (n,b) ∈ y.facts) :
    a.flags = b.flags ∧ ((∀ p, link units = .ok p → SeparateCleanup p) → ∀ u v, a.body.decl.nativeLeaf = some (.linked u) →
      b.body.decl.nativeLeaf = some (.linked v) → u.grants = v.grants) := by
  obtain ⟨p,found,h,_⟩ := delivered history first lp
  obtain ⟨q,other,g,_⟩ := delivered history next rp
  cases Except.ok.inj (other.symm.trans found)
  obtain ⟨_,_,v⟩ := h n a mx
  obtain ⟨_,_,w⟩ := g n b my
  obtain ⟨rfl,_⟩ := identity v.source w.source
  refine ⟨?_,fun sep _ _ => v.equal_grants w (sep _ found)⟩
  exact Nat.eq_of_testBit_eq (fun i => Bool.eq_iff_iff.mpr ((v.flags i).trans (w.flags i).symm))

end Reselection
end ViveProofs.Packages
