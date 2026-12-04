-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Ambient.Region.Matrix.Execution
import Vive.Core.Reference.Ambient.Region.Ordered.Plan

/-!
At the start of the postlude the same formal arguments remain available. After each store its live operands are discarded and the next iteration reads the updated memory.
-/

namespace ViveProofs.Arithmetic.Ambient.Region.Ordered

open Vive Core Reference
open Reference.Ambient.Region (Input Plan Point Atom PortKind Rule Lane)
open Reference.Ambient.Region.Matrix (Map)
open Reference.Ambient.Region.Ordered (Code Tail Ready head term operation write fold)
open IEEE.Ambient (bits wordBits)
open Matrix (SameArgs reply)
variable {t : Tail} {d : Map} {p : Checked} {q : CheckedProc} {x : Input} {i : UInt64} {s : Slots}
variable {policy : RunPolicy} {oracle : Provider.Oracle σ} {host : IEEE.Ambient.Formula.Host σ}
variable (code : Code t d p q)

private theorem ports {pt : Point d.inner} {v : Point (t.plan d)} (eq : SameArgs pt.x v.x) (used : pair ∈ d.inner.ports) :
    pair.2.eval pt = pair.2.eval v := by
  obtain ⟨kind,_,h⟩ := at_index used
  rw [h]
  cases kind <;> simp [PortKind.tag,Atom.eval,Tail.plan,eq.words,eq.views]

theorem arguments (t : Tail) (d : Map) (x : Input) :
    d.inner.arguments x = (t.plan d).arguments x := by
  apply congrArg List.toArray
  exact List.map_congr_left fun pair hit => ports (pt := d.inner.start x) (v := (t.plan d).start x) ⟨rfl,rfl⟩ hit

theorem initial (first : State (d.inner.start x) q s d.inner.bound) :
    State (t.point d x 1) q s (t.plan d).intro := by
  refine ⟨first.size,?_⟩
  intro pair h
  rcases List.mem_cons.mp h with rfl|old
  · exact first.known (d.inner.next,.vacant) (.head _)
  · have before := first.known pair (.tail _ (List.mem_append_left _ old))
    exact before.trans (congrArg some (ports (pt := d.inner.start x) (v := t.point d x 1) ⟨rfl,rfl⟩ old))

theorem advance_state (v : IEEE.Raw d.inner.p) (m : Memory)
    (h : State (answered (t.point d x i) v) q s (t.start d .advance)) :
    State (t.point d {x with mem:=m} (i+1)) q s (t.start d) := by
  refine ⟨h.size,?_⟩
  intro pair use_
  rcases List.mem_cons.mp use_ with rfl|tail
  · exact h.known (t.cursor,.advance) (.head _)
  rcases List.mem_cons.mp tail with rfl|old
  · exact h.known (d.inner.next,.vacant) (.tail _ (.head _))
  have before := h.known pair (.tail _ (.tail _ old))
  obtain ⟨k,_,item⟩ := at_index old
  rw [item] at before ⊢
  cases k <;> exact before

theorem reload (h : Ready t d x) (m : Memory) : Ready t d {x with mem:=m} :=
  ⟨⟨h.source.read,h.source.store,h.source.width⟩,h.read⟩

theorem compatible (h : Ready t d x) (eq : SameArgs x y) : Ready t d y := by
  cases x with | mk words views memory row =>
    cases y with | mk ws vs m r =>
      cases eq.words
      cases eq.views
      refine ⟨⟨h.source.read,h.source.store,h.source.width⟩,?_⟩
      intro m' i lt
      exact h.read m' i lt

theorem raw_head (t : Tail) (d : Map) (x : Input) :
    (t.lane d).word x 0 = (x.views 1).wordAt x.mem 0 d.layout := by simp [Tail.lane,Lane.word,Lane.point]

theorem operands (pt : Ready t d x) (go : i < x.words 2) : Safe (t.point d x i) (t.loads d) := by
  have first := pt.read x.mem 0 (show 0 < x.words 2 from UInt64.lt_iff_toNat_lt.mpr (by have := UInt64.lt_iff_toNat_lt.mp go; simp;omega))
  have read := pt.read x.mem i go
  have fit : (t.lane d).fits d.inner.p x i := read
  have enough : d.layout.bytes ≤ (x.views 1).length := by
    simpa [Tail.lane,Lane.point] using first.2.2.1
  have full : ((t.lane d).word x 0).toNat < 2^d.inner.p.width := first.2.2.2
  have at_ : (t.lane d).point x 0 = 0 := rfl
  simp [Safe,Tail.loads,Rule.ready,Tail.point,Tail.plan,at_,fit,full]
  exact ⟨enough,by rw [raw_head]; rfl⟩

theorem formulas (host : IEEE.Ambient.Formula.Host σ) (i : UInt64) :
    request (t.point d x i) host = operation d host x i.toNat := rfl

include code in
theorem answered_head (h : State (t.point d x i) q s (t.plan d).request) (v : IEEE.Raw d.inner.p) :
    State (answered (t.point d x i) v) q (update (d := t.plan d) s v) (t.values d) := by
  have next := answered_state code.call h v
  refine ⟨next.size,?_⟩
  intro pair used
  rcases List.mem_cons.mp used with rfl | tail
  · have old := h.known (d.inner.accumulator,.sum) (.head _)
    simp only [Atom.eval,Tail.point,Tail.plan] at old
    simp [update,Tail.plan,Atom.eval,code.distinct,old,raw_head,answered,Tail.point,head]
  · exact next.known _ tail

include code in
theorem destination {pt : Point (t.plan d)} (h : State pt q s (t.values d)) :
    s[1]? = some (some (.byteView (pt.x.views 1))) := by
  have use_ : (1,Atom.view 1) ∈ (t.plan d).ports := at_port (k := PortKind.edit) (by simp [Tail.plan,code.rows.args,Map.inputs])
  exact h.known (1,Atom.view 1) (by simp [Tail.values,Plan.response,Plan.kept,Plan.context,use_])

include code in
theorem limit (h : State (t.point d x i) q s (t.start d)) :
    s[2]? = some (some (.word (x.words 2))) := by
  have use_ : (2,Atom.word 2) ∈ (t.plan d).ports := at_port (k := PortKind.word) (by simp [Tail.plan,code.rows.args,Map.inputs])
  exact h.known _ (.tail _ (.tail _ use_))

end ViveProofs.Arithmetic.Ambient.Region.Ordered
