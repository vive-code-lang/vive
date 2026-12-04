-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Link.Directory.Values
import ViveProofs.Effects.Link.Separate

/-! Forwarding resolution keeps the ordered value declarations
    and the frame requirements. A resolved key identifies one
    original function in the collected units. A direct lookup
    keeps its body, and an alias is replaced by a value call. -/
namespace ViveProofs.Effects.Link.Directory
open Vive.Surface
open Vive.Surface.Resolve

open Environment.Declarations (value physical)

def SameValue (d r : Decl) := value r = value d ∧ physical r = physical d

private theorem unchanged (h : r.name = d.name) (v : r.value = d.value) : SameValue d r := by
  unfold SameValue value physical
  rw [h,v]
  exact ⟨rfl,rfl⟩

theorem origin (ids : Identifiers g) (q : (Names.collect g).qualifiedTypes) (build : Collect g pre)
    (unit : m ∈ pre.linked.units) (row : d ∈ m.2.declarations) (found : (pre.all.get! d.name.text).decl.value = .function fn) :
    (pre.all.get! d.name.text).decl = d := by
  have unique : DistinctNames (linkedNames pre.linked.units) := by rw [build.names]; exact ids.keys
  obtain ⟨u,member_,orig,has,hdr,form,tag,slot,_⟩ := Forward.chosen q build found
  obtain ⟨r,read,⟨v,loc,_,here⟩,_⟩ := collected build u member_ orig has
  cases Except.ok.inj (read.symm.trans slot)
  have eq := (Symbols.header member_ form slot).1
  rw [Symbols.outputName,if_pos q] at eq
  rw [Symbols.function_key,Symbols.root] at tag
  exact same_decl unique loc here unit row (eq.trans tag)

theorem stable (ids : Identifiers g) (q : (Names.collect g).qualifiedTypes) (build : Collect g pre)
    (done_ : Forward.Records .derived pre.all state) (unit : m ∈ pre.linked.units) (row : d ∈ m.2.declarations) :
    SameValue d (Resolve.replace root mod state d) := by
  have label := same_name root mod state d
  cases get : state.resolved[d.name.text]? with
  | none => exact unchanged label (unreplaced get)
  | some fn =>
    have value_ : (Resolve.replace root mod state d).value = .function fn := Forward.replaces get
    have walk := done_ _ fn get
    obtain ⟨src,hit,_⟩ := walk.procedure
    have addr := origin ids q build unit row hit
    cases walk with
    | direct got _ =>
      rw [addr] at got
      exact unchanged label (value_.trans got.symm)
    | next got fw _ made =>
      rw [addr] at got
      obtain ⟨_,body⟩ := (Forward.applied made).2.1
      simp [SameValue,required,requirement,value,value_,got,framed,body,fw]

end ViveProofs.Effects.Link.Directory
