-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Naming.Dynamic.Expand
import ViveProofs.Optimization.Naming.Dynamic.Patches
import ViveProofs.Optimization.Parameters.Incoming

/-! Canonical columns supply an original input derivation on every enabled edge. -/
namespace ViveProofs.Optimization.Naming.Dynamic
open Vive.Core SSA SSA.Builder
open ViveProofs.Optimization.Parameters (join shape)

private theorem zip_write (rs : Rows) (f : Value → Value) :
    (rs.map Prod.fst).zip ((rs.map Prod.snd).map f) = rs.map fun p => (p.1,f p.2) := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [List.map_cons,List.zip_cons_cons,ih]

private theorem projected (rs : Rows) (f : Value → Value) (h : e ∈ rs.map Prod.fst) :
    ∃ k, (e,k) ∈ rs ∧ (rs.map (fun p => (p.1,f p.2))).lookup e = some (f k) := by
  induction rs with
  | nil => contradiction
  | cons row rs ih =>
    obtain ⟨j,v⟩ := row
    by_cases eq : e = j
    · subst j
      exact ⟨v,List.mem_cons_self,by simp⟩
    obtain ⟨k,mem,found⟩ := ih (by simpa [eq] using h)
    have different : (e == j) = false := by simpa using eq
    exact ⟨k,List.mem_cons_of_mem _ mem,by simp [List.lookup_cons,different,found]⟩

theorem selected (rs : Rows) (f : Value → Value) (h : e ∈ rs.map Prod.fst) :
    ∃ k, (e,k) ∈ rs ∧ decode ((join key rs).column f) e = f k := by
  have ⟨_,size,edges⟩ := shape key (rs.map Prod.fst) rs.length rs
  change (join key rs).arity = rs.length at size
  change (join key rs).edges = _ at edges
  by_cases two : rs.length ≤ 2
  · obtain ⟨k,mem,found⟩ := projected rs f h
    refine ⟨k,mem,?_⟩
    simp only [decode,join,ViveProofs.Optimization.Parameters.small two,Parameter.column,two,if_true,zip_write,found,Option.getD_some]
  have mem : e ∈ (join key rs).edges := edges.symm ▸ h
  have large : ¬(join key rs).arity ≤ 2 := size.symm ▸ two
  obtain ⟨⟨_,k⟩,m,rfl⟩ := List.mem_map.mp h
  exact ⟨_,ViveProofs.Optimization.Parameters.lookup m,decodes _ large f mem⟩

theorem supplied {path : Routes cfg} (layout : Layout cfg) (source : Supplied cfg p) (f : Value → Value) :
    ∃ i, p.value = .param p.block i ∧ ∀ e, path.enters p.block e →
      ∃ k ∈ p.inputs, decode (p.column f) e = f k ∧ Sends path e i k := by
  cases source with
  | pack pc i rs order origins =>
    let p := join (.param pc i) rs
    have tag : p.value = .param pc i := (shape _ _ _ _).1
    have site : p.block = pc := by simp [Parameter.block,tag]
    refine ⟨i,?_,?_⟩
    · change p.value = .param p.block i; rw [site,tag]
    intro e arc
    change path.enters p.block e at arc
    rw [site] at arc
    have mem : e ∈ rs.map Prod.fst := by rw [order]; exact List.mem_reverse.mpr (path.listed arc)
    obtain ⟨v,place,eq⟩ := selected rs f mem (key:=.param pc i)
    exact ⟨v,(ViveProofs.Optimization.Parameters.inputs rs).mpr (List.mem_map_of_mem (f:=Prod.snd) place),eq,
      expand_input layout (origins _ _ place)⟩

theorem column_pc (p : Parameter) (norm) : (p.column norm).1 = p.block := by
  unfold Parameter.column
  split <;> rfl

theorem uniform (self : Value) (norm : Value → Value) (vs : List Value) (hit : self.commonBy? norm vs = some v) (raw : x ∈ vs) :
    norm x = self ∨ norm x = v := by
  induction vs with
  | nil => contradiction
  | cons h tail ih =>
    rw [Value.commonBy?] at hit
    split at hit
    · rename_i same
      rcases List.mem_cons.mp raw with rfl | mem
      · exact .inl (eq_of_beq same)
      exact ih hit mem
    split at hit <;> try contradiction
    rename_i all
    cases Option.some.inj hit
    rcases List.mem_cons.mp raw with rfl | mem
    · exact .inr rfl
    simpa using List.all_eq_true.mp all _ mem

end ViveProofs.Optimization.Naming.Dynamic
