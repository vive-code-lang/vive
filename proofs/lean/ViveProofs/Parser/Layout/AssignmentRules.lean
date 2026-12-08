-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Region
import ViveProofs.Parser.Layout.Calls.Preservation

/-! An ordered group emits ordinary conditional stores in source
    order. A later stored is guarded by the preceding branch's else.
    Each token (including a replicated destination) keeps its site. -/
namespace ViveProofs.Parser.Layout.AssignmentRules

open Vive.Surface
open Frame.Logical (placeCalls)
open Frame.Logical.AssignmentRules
open Frame.Logical.Layout (Emission)

variable {ts dst out result : Array Token} {braced : Bool}

def selected (ts : Array Token) (first : Bool) (a : Frame.Logical.Terminal.Arm last) (stored : Array Token) :=
  let at_ := ts[a.arrow]!.toSite.token
  let prior := if first then [] else [ts[a.start]!.toSite.token "else"]
  let test := if fallback ts a then [] else (Frame.Logical.ResultRules.predicate ts a).toList
  if first && fallback ts a then stored.toList
  else prior ++ test ++ [at_ "{"] ++ stored.toList ++ [at_ "}"]

theorem branch_spelling (first : Bool) (a : Frame.Logical.Terminal.Arm last) (stored : Array Token) :
    (branch ts first a stored).toList = selected ts first a stored := by
  cases first <;> cases h : fallback ts a <;> simp [branch,selected,h,List.append_assoc]

inductive Ordered (path : String) (ts : Array Token) (braced : Bool) (dst : Array Token) (start : Nat) :
    Nat → Bool → Nat → List Token → Prop where
  | done (last : ts.size ≤ i) (mode : braced = false) : Ordered path ts braced dst start i closed i []
  | close (live : i < ts.size) (stop : arm? path ts braced start i (endRow ts braced i) closed = .ok none) :
      Ordered path ts braced dst start i closed (i+1) []
  | arm {stored : Array Token} (live : i < ts.size) (a : Frame.Logical.Terminal.Arm (endRow ts braced i))
      (read : arm? path ts braced start i (endRow ts braced i) closed = .ok (some a))
      (made : body path ts braced dst a = .ok stored)
      (rest : Ordered path ts braced dst start (nextRow ts braced (endRow ts braced i)) (fallback ts a) j tail) :
      Ordered path ts braced dst start i closed j (selected ts (i == start) a stored ++ tail)

private theorem produced {out : Array Token} (h : rows path ts braced dst start i closed out = .ok (j,result)) :
    ∃ tail, Ordered path ts braced dst start i closed j tail ∧ result.toList = out.toList ++ tail := by
  rw [rows] at h
  by_cases live : i < ts.size
  · simp only [dif_pos live,bind_result] at h
    obtain ⟨choice,found,h⟩ := h
    cases choice with
    | none => cases h; exact ⟨_,.close live found,by simp⟩
    | some a =>
      dsimp only at h
      rw [bind_result] at h
      obtain ⟨stored,made,h⟩ := h
      have _step : i < nextRow ts braced (endRow ts braced i) :=
        Nat.lt_of_lt_of_le (advances ts braced i live) (next_forward ts braced (endRow ts braced i))
      obtain ⟨tail,rest,eq⟩ := produced h
      exact ⟨_,.arm live a found made rest,by simpa [branch_spelling,List.append_assoc] using eq⟩
  · simp only [dif_neg live] at h
    cases braced with
    | true => simp [failAt] at h
    | false => cases h; exact ⟨_,.done (by omega) rfl,by simp⟩
termination_by ts.size-i
decreasing_by omega

theorem Ordered.writes (p : Ordered path ts braced dst start i closed j tail)
    (suffix : result.toList = out.toList ++ tail) : rows path ts braced dst start i closed out = .ok (j,result) := by
  induction p generalizing out with
  | done h mode =>
    rw [rows,dif_neg (by omega),mode]
    have same : result = out := Array.toList_inj.mp (by simpa using suffix)
    rw [same]; rfl
  | close live stop =>
    rw [rows,dif_pos live]
    dsimp only
    rw [stop]
    have same : result = out := Array.toList_inj.mp (by simpa using suffix)
    rw [same]; rfl
  | arm live a found made rest ih =>
    rw [rows,dif_pos live]
    simp only [found,bind,Except.bind,made]
    exact ih (by simpa [branch_spelling,List.append_assoc] using suffix)

theorem rows_iff : rows path ts braced dst start i closed out = .ok (j,result) ↔
    ∃ tail, Ordered path ts braced dst start i closed j tail ∧ result.toList = out.toList ++ tail :=
  ⟨produced,fun ⟨_,p,eq⟩ => p.writes eq⟩

private theorem pred_sites (a : Frame.Logical.Terminal.Arm last) (fit : last ≤ ts.size) (src : Sites p ts.toList) :
    Sites p (Frame.Logical.ResultRules.predicate ts a).toList := by
  have test := src.item (i:=a.start) (by have := a.inside; omega)
  have arrow := src.item (i:=a.arrow) (by have := a.inside; omega)
  let raw := #[ts[a.start]!.toSite.token "if"] ++ ts.extract a.start a.arrow
  have part := src.extract a.start a.arrow
  have present : Sites p raw.toList := by simpa [raw,test] using part
  let input := raw.push (ts[a.arrow]!.toSite.token "<eof>")
  have all : Sites p input.toList := by simp [input,present,arrow]
  unfold Frame.Logical.ResultRules.predicate
  dsimp only
  split
  · intro t mem
    rw [Array.toList_pop] at mem
    rcases (Calls.preservation input).member ((List.dropLast_sublist _).subset mem) with old | ⟨k,hk,_,_,rfl⟩
    · exact all _ old
    · exact all.item hk
  · exact present

private theorem selected_sites {stored : Array Token} (a : Frame.Logical.Terminal.Arm last) (fit : last ≤ ts.size)
    (src : Sites p ts.toList) (val : Sites p stored.toList) :
    Sites p (selected ts first a stored) := by
  have test := src.item (i:=a.start) (by have := a.inside; omega)
  have arrow := src.item (i:=a.arrow) (by have := a.inside; omega)
  cases first <;> cases h : fallback ts a <;> simp [selected,h,pred_sites a fit src,test,arrow,val]

private theorem written_sites (h : Emission.Emitted line deep e) (src : Sites p line.toList) (ne : 0 < line.size) :
    Sites p (e.write #[]).toList := by
  have anchor := h.anchored
  have text := h.sites src ne
  have site := src.item (i:=0) ne
  cases eq : e.ending <;> simp only [eq,Emission.Anchored] at anchor <;> simp [Emission.write,eq,anchor,text,site]

private theorem writtenMarks (src : Sites p out.toList) (here : p t.toSite) :
    Sites p (Frame.Logical.Arguments.write t marks out).toList := by
  induction marks generalizing out with
  | nil => simp [Frame.Logical.Arguments.write,src,here]
  | cons k ks ih =>
    rw [Frame.Logical.Arguments.write]
    exact ih (by simp [src,here])

private theorem markedSites (src : Sites p out.toList) (items : Sites p rest) :
    Sites p (Frame.Logical.Arguments.expand ts rest i out s outer).toList := by
  induction rest generalizing out i s outer with
  | nil => exact src
  | cons t rest ih =>
    rw [Frame.Logical.Arguments.expand]
    obtain ⟨h,others⟩ := Sites.cons.mp items
    exact ih (writtenMarks src h) others

private theorem operandSites (src : Sites p ts.toList) (a : Frame.Logical.Terminal.Arm last) (bound : last ≤ ts.size) :
    Sites p (operands ts a).toList := by
  let at_ := ts[a.arrow]!.toSite
  let raw := (ts.extract (a.arrow+1) last).push (at_.token ";")
  let scope := Frame.Logical.Arguments.beginning (.results at_.line) raw 0
  have arrow := src.item (i:=a.arrow) (by have := a.inside; omega)
  have payload : Sites p raw.toList := by simpa [raw,at_,arrow] using src.extract (a.arrow+1) last
  have all := markedSites (ts:=raw) (i:=0) (s:=scope) (outer:=[]) (out:=#[]) (by simp) payload
  unfold operands
  dsimp only
  rw [Array.toList_pop]
  exact fun t mem => all _ ((List.dropLast_sublist _).subset mem)

private theorem body_sites {a : Frame.Logical.Terminal.Arm last} (h : body path ts braced dst a = .ok stored)
    (bound : last ≤ ts.size) (fit : 0 < dst.size) (orig : Sites p dst.toList) (src : Sites p ts.toList) : Sites p stored.toList := by
  unfold body at h
  cases braced
  · simp only [Bool.false_eq_true,↓reduceIte,pure_bind,bind_result] at h
    obtain ⟨e,emit,equal⟩ := h
    cases equal
    have z := operandSites src a bound
    exact written_sites (Emission.emit_iff.mp emit) (by simp [orig,z]) (by simp; omega)
  · cases h
    rw [Array.toList_append,Emission.updated,Sites.append]
    have raw := src.extract (a.arrow+1) last
    exact ⟨Emission.ordinary_sites (by rw [Array.toList_append]; exact Sites.append.mpr ⟨orig,raw⟩),src.extract _ _⟩

private theorem endRow_bound (braced : Bool) (live : i < ts.size) : endRow ts braced i ≤ ts.size := by
  unfold endRow
  split
  · exact ((Calls.through_iff (take:=_) (Nat.succ_le_of_lt live)).mp rfl).bound
  · exact stop_bound (by omega)

theorem Ordered.sites (h : Ordered path ts braced dst start i closed j tail)
    (src : Sites p ts.toList) (fit : 0 < dst.size) (orig : Sites p dst.toList) : Sites p tail := by
  induction h with
  | done _ _ | close _ _ => exact Sites.nil
  | arm live a found made rest ih =>
    have last := endRow_bound braced live
    exact Sites.append.mpr ⟨selected_sites a last src (body_sites made last fit orig src),ih⟩

theorem indented_sites (h : indented path ts = .ok e) (src : Sites p ts.toList) :
    Sites p (spelling e) := by
  unfold indented at h
  dsimp only at h
  rw [bind_result] at h
  obtain ⟨⟨j,words⟩,written,equal⟩ := h
  cases equal
  change Sites p words.toList
  obtain ⟨suffix,ok,eq⟩ := produced written
  simp only [Array.toList_empty,List.nil_append] at eq
  rw [eq]
  by_cases live : 0 < ts.size
  · have first : 1 ≤ headerEnd ts := by
      unfold headerEnd
      dsimp only
      split
      · omega
      · exact advances ts false 0 live
    exact ok.sites src (by simp; omega) (src.extract _ _)
  · cases ok with
    | done => exact Sites.nil
    | close fit | arm fit => omega

end ViveProofs.Parser.Layout.AssignmentRules
