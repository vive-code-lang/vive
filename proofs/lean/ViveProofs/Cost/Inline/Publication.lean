-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Inline.Instantiation
import ViveProofs.Cost.Inline.Trace

/-! At each publication round the known flags already justify parametric inline layouts. A successful final table covers every nominal declaration. -/
namespace ViveProofs.Cost.Inline

open Vive.Core Vive.Core.Check.Inline

variable {rs : List Record}

private def Issued (target : List Record) (rows : Array Record) (x : Fin rows.size × List Bool) := Header target rows[x.1].name x.2

private def Eligible (target : List Record) (rows : Array Record) (b : Batch rows.size) := ∀ item ∈ b.ready, Issued target rows item

private theorem scanned {rows : Array Record} (embed : Embeds rows.toList target)
    (prior : Sound target known) (xs : List (Fin rows.size)) (b : Batch rows.size) (ok : Eligible target rows b) :
    Eligible target rows (xs.foldl (scan rows known level) b) := by
  induction xs generalizing b with
  | nil => exact ok
  | cons i xs ih =>
    rw [List.foldl_cons]
    apply ih
    unfold scan
    cases h : inspect known rows[i]
    · exact ok
    intro item mem
    rcases Array.mem_push.mp mem with prev|rfl
    · exact ok _ prev
    exact (embed _ (Array.mem_toList.mpr (Array.getElem_mem i.isLt))).header prior h

private structure Valid (target : List Record) (rows : Array Record) (known : Known) : Prop where
  sound : Sound target known
  origin : ∀ n ∈ known.keys, n ∈ rows.toList.map Record.name

private theorem installed {rows : Array Record} (xs : List (Fin rows.size × List Bool)) (s : State rows.size)
    (ok : Valid target rows s.known) (send : ∀ x ∈ xs, Issued target rows x) : Valid target rows (xs.foldl (wake rows) s).known := by
  induction xs generalizing s with
  | nil => exact ok
  | cons item xs ih =>
    rw [List.foldl_cons]
    refine ih _ ?_ (List.forall_mem_cons.mp send).2
    let k := rows[item.1].name
    change Valid target rows (s.known.insert k item.2)
    constructor
    · intro n flags h
      rw [Std.HashMap.getElem?_insert] at h
      split at h
      · rename_i yes
        rw [←beq_iff_eq.mp yes,←Option.some.inj h]
        exact send _ List.mem_cons_self
      exact ok.sound _ _ h
    intro n member_
    simp only [Std.HashMap.mem_keys,Std.HashMap.mem_insert] at member_
    rcases member_ with hit|old
    · rw [←beq_iff_eq.mp hit]
      exact List.mem_map_of_mem (Array.mem_toList.mpr (Array.getElem_mem item.1.isLt))
    exact ok.origin n (Std.HashMap.mem_keys.mpr old)

private theorem advance {rows : Array Record} (embed : Embeds rows.toList target) (s : State rows.size)
    (ok : Valid target rows s.known) : Valid target rows (next rows s).known := by
  rw [next,←Array.foldl_toList]
  apply installed
  · exact ok
  have available : Eligible target rows (batch rows s) := by
    rw [batch,←Array.foldl_toList]
    exact scanned embed ok.sound _ _ (by simp [Eligible])
  exact fun _ h=>available _ (Array.mem_toList.mp h)

private theorem accepted {rows : Array Record} (embed : Embeds rows.toList target)
    {s done : State rows.size} {path : List (State rows.size)} (t : Trace rows s path done) (ok : Valid target rows s.known) : Valid target rows done.known := by
  induction t with
  | stop _ => exact ok
  | level _ _ ih => exact ih (advance embed _ ok)

private theorem full {rows : Array Record} (ok : Valid target rows known) (size : known.size = rows.size)
    (found : n ∈ rows.toList.map Record.name) : n ∈ known := by
  apply Std.HashMap.mem_keys.mp
  apply Classical.byContradiction
  intro bad
  have distinct : known.keys.Nodup := by simpa only [List.Nodup,beq_eq_false_iff_ne] using known.distinct_keys
  have include_ : ∀ x ∈ n :: known.keys, x ∈ rows.toList.map Record.name := List.forall_mem_cons.mpr ⟨found,ok.origin⟩
  have h := Worklist.within (f:=fun _=>1) (List.nodup_cons.mpr ⟨bad,distinct⟩) (fun i hi _=>include_ i hi)
  simp [Worklist.weight_one,Std.HashMap.length_keys,size] at h
  omega

theorem resolved_in (embed : Embeds rs target) (run : levels rs = .ok ranks) : Supplies rs target := by
  let rows := rs.toArray
  let out := walk rows (initial rows.size)
  have size : out.known.size = rows.size := by
    unfold levels at run
    dsimp only at run
    split at run <;> try contradiction
    exact beq_iff_eq.mp (by assumption)
  obtain ⟨_,trace_⟩ := terminates rows (initial rows.size)
  have solved : Valid target rows out.known := accepted (by simpa [rows] using embed) trace_ ⟨by simp [Sound,initial],by simp [initial]⟩
  intro r m
  have member : r.name ∈ rows.toList.map Record.name := by simpa [rows] using List.mem_map_of_mem (f:=Record.name) m
  have stored := full solved size member
  exact (solved.sound _ _ (Std.HashMap.getElem?_eq_some_getElem (h':=stored))).parametric

theorem resolved (unique : (rs.map Record.name).Nodup) (run : levels rs = .ok ranks) : Layouts rs :=
  (resolved_in (.self unique) run).layouts

end ViveProofs.Cost.Inline
