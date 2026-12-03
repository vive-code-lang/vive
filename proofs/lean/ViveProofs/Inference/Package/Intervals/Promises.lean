-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Promises
import ViveProofs.Inference.Package.Intervals.Summary

/-! Every numeric offer in a public package contract came from a
    checked required definition. Replacing it preserves the published
    frame and every previously permitted legal interval. -/

namespace ViveProofs.Packages.Contracts

open Lean Vive.Compiler.Package
open Vive.Surface.Package (SourceScheme)
open Inference.Package.Intervals (archive_canonical)

variable {u v : Public} {left right expected actual : Json} {keys next : Keys} {ms ns : Modules}

theorem Report.canonical (report : Report u left keys ms expected) (pub : Revealed keys ms name old) :
    Canonical old.requirements := by
  obtain ⟨_,_,_,_,_,loaded,hit,_⟩ := report.surface pub
  exact archive_canonical loaded hit

def PreservesDomains (prior current : SourceScheme) :=
  Frame.Agree (header current) (header prior) ∧ Widens prior.requirements current.requirements

theorem Report.compatible_iff (r : Report u left keys ms expected) (h : Revealed keys ms name old) (cur : SourceScheme) :
    Compatible old cur ↔ PreservesDomains old cur := by
  unfold Compatible PreservesDomains
  rw [implies_iff (r.canonical h)]

theorem Report.offer_iff (r : Report u left keys ms expected) (h : Revealed keys ms name old) (cur : SourceScheme) :
    Entry (Promises.schemeOffer old) (Promises.schemeOffer cur) ↔ PreservesDomains old cur :=
  compatibility.trans (r.compatible_iff h cur)

def RetainsMembers (u : Public) (keys : Keys) (ms : Modules) (v : Public) (next : Keys) (ns : Modules) :=
  ∀ old, PublicMember u keys old → ∃ cur, PublicMember v next cur ∧ nameOf cur = nameOf old ∧
    Replaces old (layout u keys ms old) cur (layout v next ns cur)

def RetainsSchemes (keys : Keys) (ms : Modules) (next : Keys) (ns : Modules) :=
  ∀ name old, Revealed keys ms name old → ∃ cur, Revealed next ns name cur ∧ PreservesDomains old cur

theorem Report.upgrade_iff (r : Report u left keys ms expected) :
    Upgrade u keys ms v next ns ↔ RetainsMembers u keys ms v next ns ∧ RetainsSchemes keys ms next ns := by
  constructor
  · intro up
    refine ⟨up.members,?_⟩
    intro name old h
    obtain ⟨cur,pub,ok⟩ := up.schemes name old h
    exact ⟨cur,pub,(r.compatible_iff h cur).mp ok⟩
  · rintro ⟨mem,schemes⟩
    refine ⟨mem,?_⟩
    intro name old h
    obtain ⟨cur,pub,ok⟩ := schemes name old h
    exact ⟨cur,pub,(r.compatible_iff h cur).mpr ok⟩

/-- An emitted manifest is met exactly when the replacement supplies
    the requested members and numeric schemes under their qualified
    names, respecting the ordinary permissions and numeric domains. -/
theorem Report.check_domains (r : Report u left keys ms expected) :
    Promises.check v right expected = .ok () ↔
      ∃ ns actual, Report v right (required expected) ns actual ∧
        RetainsMembers u keys ms v (required expected) ns ∧ RetainsSchemes keys ms (required expected) ns := by
  rw [applies r]
  simp only [r.upgrade_iff]

end ViveProofs.Packages.Contracts
