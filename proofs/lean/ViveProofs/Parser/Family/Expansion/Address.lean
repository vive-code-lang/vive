-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Expansion.Source
import ViveProofs.Parser.Family.Fragment.Source

/-! A unique address for each emitted row of the public source
    expansion. It starts at a declaration event and follows the
    selected member at each nested fragment call, ending at the
    row whose origin the compiler retained. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamilies expandFamilies)
open Vive.Surface.Frame.FamilyPass (Prepared prepare)
open Vive.Surface.Frame.FamilyFragment (execute finish)
open Fragment (Tree Roots leaves packed)
open Vive.Core.Result (bind_ok)

namespace Expansion
open Fragment (Track Chain Authored)
open Vive.Source (Files expandFrame)

structure Address where
  index : Nat
  root : ExpandedRow
  hops : List Fragment.Hop

def Reached (file : Option String) (src : String) (deps : DeclarationFamilies) (i : Nat) (a : Address) (r : ExpandedRow)
    (codes : Vive.Surface.Frame.Codes := {}) :=
  Directive.Requested src ∧ ∃ p ts, Trace (file.getD "<source>") src deps p ts codes ∧ Changed src p ∧
    Track ts i a.index a.root a.hops r

theorem reached_iff {i : Nat} (f : File file text deps rows codes) : rows[i]? = some x ↔ ∃ a, Reached file text deps i a x codes := by
  obtain ⟨requested,p,ts,trace,change_,rfl⟩ := f
  constructor
  · intro hit
    obtain ⟨idx,top,hops,path⟩ := Fragment.track_iff.mp hit
    exact ⟨⟨idx,top,hops⟩,requested,p,ts,trace,change_,path⟩
  · rintro ⟨_,_,_,_,h,_,path⟩
    rw [(trace.unique h).2]
    exact path.leafAt

theorem Reached.unique (h : Reached file text deps i a x codes) (k : Reached file text deps i b y codes) : a = b ∧ x = y := by
  obtain ⟨_,_,_,p,_,path⟩ := h
  obtain ⟨_,_,_,q,_,other⟩ := k
  rw [(p.unique q).2] at path
  obtain ⟨i,root,steps,eq⟩ := path.unique other rfl
  cases a; cases b
  cases i; cases root; cases steps
  exact ⟨rfl,eq⟩

theorem Reached.start (h : Reached file src deps i a r codes) :
    let path := file.getD "<source>"
    ∃ p lines es last, Pass.Document path src deps p lines es last codes ∧
      Output.Position Pass.Event.rows es a.index a.root ∧ Chain path p.families [] a.root a.hops r := by
  obtain ⟨_,p,_,trace,_,track⟩ := h
  obtain ⟨lines,es,last,doc⟩ := trace.declarations
  obtain ⟨at_,chain⟩ := Fragment.Series.chain trace.fragments track
  exact ⟨p,lines,es,last,doc,doc.origin_iff.mp (by simpa using at_),chain⟩

theorem Reached.authored {files : Files} (h : Reached (some path) src (files.importedFamilies inventory path) i a r codes)
    (loaded : files.availableFamilies = .ok inventory) (stored : (path,src) ∈ files.texts) (mem : x ∈ a.hops) :
    Authored files path src x := by
  obtain ⟨_,_,_,_,doc,_,chain⟩ := h.start
  exact chain.authored loaded stored doc mem

theorem Reached.last (h : Reached file src deps i a r codes) :
    r = (a.hops.getLast?.map Fragment.Hop.child).getD a.root := by
  obtain ⟨_,_,_,_,_,_,chain⟩ := h.start
  exact chain.finish

theorem addresses_iff (generated : expandFrame file text deps codes = .ok (some out)) :
    out.site? (i+1) = some site ↔ ∃ a r, Reached file text deps i a r codes ∧ r.origin = site := by
  obtain ⟨rows,f,_⟩ := source_iff.mp generated
  rw [site_iff f generated]
  constructor
  · rintro ⟨r,hit,eq⟩; obtain ⟨a,path⟩ := (reached_iff f).mp hit; exact ⟨a,r,path,eq⟩
  · rintro ⟨a,r,path,eq⟩; exact ⟨r,(reached_iff f).mpr ⟨a,path⟩,eq⟩

end Expansion

end ViveProofs.Parser.Family
