-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Resolve.Parameters
import ViveProofs.Surface.Rewrite.Arrays

/-! A package implementation may rename parameters by
    position. The physical forwarding pass reverses that rename
    to expose the shared labels, retaining the implementation's
    types and access modes. Parent references follow the rename. -/

namespace ViveProofs.Inference.Package.Implementation

open Vive.Surface

open Resolve
open ViveProofs.Surface.Rewrite (mapM_ok)

def labels (ps : Array ParamDecl) := ps.map (·.name.text)
def slots (ps : Array ParamDecl) := ps.map (fun p => (p.type,p.mode))

structure Renamed (before : Array ParamDecl) (ns : Array Token) (after : Array ParamDecl) : Prop where
  names : after.map (·.name) = ns
  types : slots after = slots before

private theorem rename_one (ok : renameParameter path parents n p = .ok out) :
    out.name = n ∧ out.type = p.type ∧ out.mode = p.mode ∧ out.origin = p.origin.bind (parents[·.text]?) := by
  unfold renameParameter at ok
  obtain ⟨orig,got,ok⟩ := ViveProofs.Surface.Rewrite.bind_ok.mp ok
  cases ok
  refine ⟨rfl,rfl,rfl,?_⟩
  cases src : p.origin with
  | none => simp [src,Option.mapM] at got; cases got; rfl
  | some old =>
    cases hit : parents[old.text]? <;> simp [src,Option.mapM,hit] at got
    · cases got
    · cases got; simp [hit]

theorem rename_parameters {ps : Array ParamDecl} {ns : Array Token} (arity : ps.size = ns.size) (ok : renameParameters path ps ns = .ok out) : Renamed ps ns out := by
  unfold renameParameters at ok
  obtain ⟨count,each⟩ := (mapM_ok _ _ _).mp ok
  have size : out.size = ns.size := by simpa [arity] using count.symm
  have facts (i) (h : i < out.size) (a : i < ns.size) (b : i < ps.size) :
      out[i].name = ns[i] ∧ out[i].type = ps[i].type ∧ out[i].mode = ps[i].mode := by
    have at_ := each i (by simp [arity,a]) h
    rw [Array.getElem_zip] at at_
    obtain ⟨nm,t,mode,_⟩ := rename_one at_
    exact ⟨nm,t,mode⟩
  constructor
  · apply Array.ext (by simp [size])
    intro i l r
    rw [Array.getElem_map]
    exact (facts i (size.symm ▸ r) r (arity.symm ▸ r)).1
  · unfold slots
    apply Array.ext (by simp [size,arity])
    intro i l r
    have a : i < out.size := by simpa using l
    obtain ⟨_,t,m⟩ := facts i a (size ▸ a) (by simpa using r)
    simp [t,m]

/-- A loan continues to name the same parent position after renaming. -/
theorem rename_parent {ps : Array ParamDecl} {ns : Array Token} (arity : ps.size = ns.size)
    (distinct : (labels ps).toList.Nodup) (i j : Nat) (c : i < ps.size) (parent : j < ps.size)
    (src : ps[i].origin = some origin) (matches_ : ps[j].name.text = origin.text)
    (ok : renameParameters path ps ns = .ok out) :
    ∃ b : i < out.size, out[i].origin = some (ns[j]'(arity ▸ parent)) := by
  let pairs := ((labels ps).zip ns).toList
  have size : pairs.length = ps.size := by simp [pairs,labels,arity]
  have named (k : Nat) (h : k < pairs.length) : pairs[k].1 = (labels ps).toList[k]'(by simpa [labels,size] using h) := by
    simp [pairs]
  have uniq : pairs.Pairwise (fun a b => (a.1 == b.1) = false) := by
    apply List.pairwise_iff_getElem.mpr
    intro a b l r lt
    rw [named a l,named b r]
    simp only [beq_eq_false_iff_ne]
    exact List.pairwise_iff_getElem.mp distinct _ _ _ _ lt
  have key : (origin.text,ns[j]'(arity ▸ parent)) ∈ pairs := by
    have seen := List.getElem_mem (l := pairs) (n := j) (by simpa [size] using parent)
    simpa [pairs,labels,matches_] using seen
  have lookup : (Std.HashMap.ofList pairs)[origin.text]? = some (ns[j]'(arity ▸ parent)) :=
    Std.HashMap.getElem?_ofList_of_mem (by simp) uniq key
  unfold renameParameters at ok
  obtain ⟨count,each⟩ := (mapM_ok _ _ _).mp ok
  have pos : i < (ns.zip ps).size := by simpa [←arity] using c
  have at_ := each i pos (count ▸ pos)
  rw [Array.getElem_zip] at at_
  refine ⟨count ▸ pos,?_⟩
  rw [(rename_one at_).2.2.2,src]
  exact lookup

theorem shared_labels {headers : Std.HashMap String FunctionType} {t : Token} (found : headers[t.text]? = some sig)
    (ok : (ForwardPolicy.shared headers).parameters path t ps = .ok visible) :
    labels visible = sig.params.map Prod.fst ∧ slots visible = slots ps := by
  simp only [ForwardPolicy.parameters,found] at ok
  split at ok <;> try contradiction
  rename_i eq
  have size : ps.size = sig.params.size := by exact (by simpa using eq : sig.params.size = ps.size).symm
  let pairs := ps.zip sig.params
  split at ok
  · rename_i same
    cases Except.ok.inj ok
    refine ⟨?_,rfl⟩
    unfold labels
    apply Array.ext (by simp [size])
    intro i l _
    have h : i < ps.size := by simpa using l
    have x := Array.all_eq_true.mp same i (by simp [←size,h])
    simpa using x
  · let names := pairs.map fun (p,decl) => {p.name with text := decl.1}
    have count : ps.size = names.size := by simp [names,pairs,size]
    have h := rename_parameters count ok
    refine ⟨?_,h.types⟩
    have label := congrArg (Array.map Token.text) h.names
    have eqv : names.map Token.text = sig.params.map Prod.fst := by
      apply Array.ext (by simp [names,pairs,size])
      intro i l r
      simp [names,pairs]
    simpa [labels,Array.map_map,Function.comp_def] using label.trans eqv

end ViveProofs.Inference.Package.Implementation
