-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Expansion.Source
import ViveProofs.Parser.Family.Fragment.Source

/-! A unique address for each emitted row of the public source
    expansion. It starts at a declaration event and follows the
    selected member at each nested fragment call, ending at the
    selected row and its placement in the final expansion. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamilies expandFamilies)
open Vive.Surface.Frame.FamilyPass (Prepared prepare)
open Vive.Surface.Frame.FamilyFragment (execute finish)
open Fragment (Tree Roots leaves packed)
open Vive.Core.Result (bind_ok)

namespace Expansion
open Fragment (Track Chain Authored)
open Vive.Source (Files expandFrame)

open Vive.Surface.Frame.FamilyFragment.Body (Placement align render)
open Vive.Surface.Frame.FamilyBody (padding)

structure Address where
  index : Nat
  root : ExpandedRow
  hops : List Fragment.Hop
  shift : Int

def Address.leaf (a : Address) := (a.hops.getLast?.map Fragment.Hop.child).getD a.root

def Address.indent (a : Address) := (padding a.leaf.text + a.shift).toNat

private theorem read_eq (rs : Array ExpandedRow) (p : Placement rs.size) :
    p.read rs = align rs[p.index] (padding rs[p.index].text + p.shift).toNat := by
  by_cases zero : p.shift = 0 <;> simp [Placement.read,zero,align]

def pick (rs : Array ExpandedRow) (order : Option (Array (Placement rs.size))) (i : Nat) : Option (Placement rs.size) :=
  match order with
  | none => if h : i < rs.size then some ⟨⟨i,h⟩,0⟩ else none
  | some items => items[i]?

theorem selected (rs : Array ExpandedRow) (order : Option (Array (Placement rs.size))) (i : Nat) :
    (render rs order).toList[i]? = (pick rs order i).map (Placement.read rs) := by
  cases order with
  | none => by_cases h : i < rs.size <;> simp [render,pick,h,Placement.read,align]
  | some items => simp [render,pick]

def Reached (file : Option String) (src : String) (deps : DeclarationFamilies) (i : Nat) (a : Address) (r : ExpandedRow)
    (codes : Vive.Surface.Frame.Codes := {}) :=
  Directive.Requested src ∧ ∃ p ts, Trace (file.getD "<source>") src deps p ts codes ∧ Changed src p ∧
    ∃ order place, Vive.Surface.Frame.FamilyFragment.Body.place (file.getD "<source>") (leaves ts).toArray (Fragment.blocks p ts) = .ok order ∧
      pick (leaves ts).toArray order i = some place ∧
      Track ts place.index a.index a.root a.hops a.leaf ∧ a.shift = place.shift ∧ r = align a.leaf a.indent

theorem reached_iff {i : Nat} (f : File file text deps rows codes) : rows[i]? = some x ↔ ∃ a, Reached file text deps i a x codes := by
  obtain ⟨requested,p,ts,trace,change_,order,chosen,rfl⟩ := f
  rw [selected]
  change Placement.read (leaves ts).toArray <$> pick (leaves ts).toArray order i = some x ↔ _
  rw [Option.map_eq_some]
  constructor
  · rintro ⟨place,hit,rfl⟩
    have leaf : (leaves ts)[place.index.val]? = some (leaves ts).toArray[place.index] := by
      have := place.index.isLt
      simp_all
    obtain ⟨idx,top,hops,path⟩ := Fragment.track_iff.mp leaf
    have eq := (trace.fragments.chain path).2.finish
    refine ⟨⟨idx,top,hops,place.shift⟩,requested,p,ts,trace,change_,order,place,chosen,hit,?_,rfl,?_⟩
    · rwa [eq] at path
    · simp [read_eq,Address.indent,Address.leaf,←eq]
  · rintro ⟨a,_,_,_,h,_,_,place,other,hit,path,indent,rfl⟩
    obtain ⟨rfl,rfl⟩ := trace.unique h
    rw [←Except.ok.inj (chosen.symm.trans other)] at hit
    refine ⟨place,hit,?_⟩
    have leaf := path.leafAt
    have := place.index.isLt
    simp_all [read_eq,Address.indent]

theorem Reached.unique (h : Reached file text deps i a x codes) (k : Reached file text deps i b y codes) : a = b ∧ x = y := by
  obtain ⟨_,_,_,p,_,_,_,one,left,path,w,rfl⟩ := h
  obtain ⟨_,_,_,q,_,_,_,two,right,other,v,rfl⟩ := k
  obtain ⟨rfl,rfl⟩ := p.unique q
  cases Except.ok.inj (one.symm.trans two)
  cases Option.some.inj (left.symm.trans right)
  obtain ⟨i,root,steps,_⟩ := path.unique other rfl
  have eq := w.trans v.symm
  cases a; cases b
  cases i; cases root; cases steps; cases eq
  exact ⟨rfl,rfl⟩

theorem Reached.start (h : Reached file src deps i a r codes) :
    let path := file.getD "<source>"
    ∃ p lines es last, Pass.Document path src deps p lines es last codes ∧
      Output.Position Pass.Event.rows es a.index a.root ∧ Chain path p.families {root:=1+a.index} a.root a.hops a.leaf := by
  obtain ⟨_,p,_,trace,_,_,_,_,_,track,_⟩ := h
  obtain ⟨lines,es,last,doc⟩ := trace.declarations
  obtain ⟨at_,chain⟩ := Fragment.Series.chain trace.fragments track
  exact ⟨p,lines,es,last,doc,doc.origin_iff.mp (by simpa using at_),chain⟩

theorem Reached.authored {files : Files} (h : Reached (some path) src (files.importedFamilies inventory path) i a r codes)
    (loaded : files.availableFamilies = .ok inventory) (stored : (path,src) ∈ files.texts) (mem : x ∈ a.hops) :
    Authored files path src x := by
  obtain ⟨_,_,_,_,doc,_,chain⟩ := h.start
  exact chain.authored loaded stored doc mem

theorem Reached.last (h : Reached file src deps i a r codes) :
    r = align a.leaf a.indent := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,last⟩ := h
  exact last

/-- Moving a fragment body to its caller's indentation keeps the final
    template's local names and all marks forwarded by its arguments. -/
theorem Reached.fragment (h : Reached file src deps i a r codes) (last : a.hops.getLast? = some x) :
    r.origin.fragment = (Collection.site x.use.family x.index x.use.keys).fragment := by
  obtain ⟨_,_,_,_,_,_,chain⟩ := h.start
  obtain ⟨pre,eq⟩ := List.getLast?_eq_some_iff.mp last
  have scope := (chain.item eq).fragment
  rw [h.last,Address.leaf,last]
  dsimp only [align]
  split <;> exact scope

theorem addresses_iff (generated : expandFrame file text deps codes = .ok (some out)) :
    out.site? (i+1) = some site ↔ ∃ a r, Reached file text deps i a r codes ∧ r.origin = site := by
  obtain ⟨rows,f,_⟩ := source_iff.mp generated
  rw [site_iff f generated]
  constructor
  · rintro ⟨r,hit,eq⟩; obtain ⟨a,path⟩ := (reached_iff f).mp hit; exact ⟨a,r,path,eq⟩
  · rintro ⟨a,r,path,eq⟩; exact ⟨r,(reached_iff f).mpr ⟨a,path⟩,eq⟩

end Expansion

end ViveProofs.Parser.Family
