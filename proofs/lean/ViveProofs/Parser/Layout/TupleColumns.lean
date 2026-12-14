-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Result.Lists
import Vive.Surface.Frame.TupleColumns
import ViveProofs.Parser.Column
import ViveProofs.Parser.Cursor

/-! Tuple expressions preserve their written parts. A projection selects
    the same destination from every column, including nested operands. -/
namespace ViveProofs.Parser.Layout.TupleColumns
open Vive.Surface
open Frame.TupleColumns
open ViveProofs.Parser.Column (Read)

def Marker (ts : Array Token) (i : Nat) (col : Vive.Surface.Column) :=
  ∃ t, ts[i]? = some t ∧ t.text = "each" ∧ (i = 0 ∨ ts[i-1]!.text ∉ [".","::"]) ∧
    Vive.Surface.Column.separated ts (i+1) ∧ Read ts (i+1) col

theorem marked : column? ts i = some col ↔ Marker ts i col := by
  by_cases start : i = 0 <;>
    simp [start,column?,Marker,Option.bind_eq_some,guard,Alternative.failure,←Column.recognized,and_comm,and_left_comm,and_assoc]

def Terminal (t : Token) := t.text = ";" ∨ t.text = "<eof>"

/-- The first terminal ends the scan. Every marker before it consumes
    one whole column and leaves its inner operands to the selected row. -/
inductive Plan (ts : Array Token) (width : Nat) : Nat → Columns → Nat → Prop where
  | limit (end_ : ts.size ≤ i) : Plan ts width i [] (ts.size-1)
  | boundary (h : i < ts.size) (end_ : Terminal ts[i]) : Plan ts width i [] i
  | keep (h : i < ts.size) (live : ¬Terminal ts[i]) (plain : ∀ col, ¬Marker ts i col)
      (next : Plan ts width (i+1) cols stop) : Plan ts width i cols stop
  | take (h : i < ts.size) (live : ¬Terminal ts[i]) (pick : Marker ts i col)
      (wide : col.cells.size = width) (next : Plan ts width col.stop cols stop) :
      Plan ts width i ((i,col)::cols) stop

private theorem Marker.read (m : Marker ts i col) : Read ts (i+1) col := by
  obtain ⟨_,_,_,_,_,r⟩ := m
  exact r

private theorem collected (ok : collect path ts width i acc = .ok (result,stop)) :
    ∃ cols, Plan ts width i cols stop ∧ result = acc.reverse ++ cols := by
  rw [collect] at ok
  split at ok
  · rename_i h
    dsimp only at ok
    split at ok
    · rename_i end_
      cases ok
      exact ⟨[],.boundary h (by simpa [Terminal] using end_),by simp⟩
    rename_i live
    have plain : ¬Terminal ts[i] := by simpa [Terminal] using live
    cases eq : column? ts i with
    | none =>
      rw [eq] at ok
      obtain ⟨cols,more,rfl⟩ := collected ok
      exact ⟨cols,.keep h plain (by simp [←marked,eq]) more,rfl⟩
    | some col =>
      rw [eq] at ok
      dsimp only at ok
      split at ok
      · rename_i size
        have pick := marked.mp eq
        have bound := pick.read.payload.1
        rw [Nat.max_eq_right (by omega)] at ok
        obtain ⟨cols,more,rfl⟩ := collected ok
        exact ⟨(i,col)::cols,.take h plain pick (beq_iff_eq.mp size) more,by simp⟩
      · contradiction
  · cases ok
    exact ⟨[],.limit (by omega),by simp⟩
termination_by ts.size - i
decreasing_by all_goals omega

private theorem Plan.first (p : Plan ts width pos entries stop) (hit : entries = (i,col)::tail) :
    pos ≤ i ∧ Read ts (i+1) col ∧ col.cells.size = width ∧ Plan ts width col.stop tail stop := by
  induction p with
  | limit | boundary => contradiction
  | keep _ _ _ _ ih =>
    obtain ⟨before,rest⟩ := ih hit
    exact ⟨by omega,rest⟩
  | take _ _ mark size rest _ => cases hit; exact ⟨by omega,mark.read,size,rest⟩

private theorem Plan.run (p : Plan ts width i cols stop) (prior : Columns) :
    collect path ts width i prior = .ok (prior.reverse ++ cols,stop) := by
  induction p generalizing prior with
  | limit h => rw [collect,dif_neg (by omega)]; simp
  | boundary h end_ =>
    rw [collect,dif_pos h]
    simp [Terminal] at end_
    simp [end_]
  | keep h live skip next ih =>
    rename_i i cols stop
    have plain : column? ts i = none := by
      cases eq : column? ts i with
      | none => rfl
      | some col => exact (skip col (marked.mp eq)).elim
    rw [collect,dif_pos h]
    simp [Terminal] at live
    simp [live,plain,ih]
  | take h live marker size tail ih =>
    have bound := marker.read.payload.1
    rw [collect,dif_pos h]
    simp [Terminal] at live
    simp [live,marked.mpr marker,size,Nat.max_eq_right (Nat.le_of_lt (Nat.lt_of_succ_lt bound)),ih]

theorem plan_iff : collect path ts width i = .ok (cols,stop) ↔ Plan ts width i cols stop := by
  refine ⟨?_,fun p => p.run []⟩
  intro ok
  obtain ⟨_,p,rfl⟩ := collected ok
  exact p

/-- The destination index stays fixed under nested projection. The
    untouched spans and the final terminal are copied verbatim. -/
inductive Project (width row : Nat) : Array Token → Nat → Nat → Columns → Array Token → Array Token → Prop where
  | done : Project width row ts pos stop [] acc (acc ++ ts.extract pos (stop+1))
  | more (read : Read ts (i+1) col) (size : col.cells.size = width) (hit : col.cells[row]? = some cell)
      (plan : col.grouped → Plan cell width 0 inside last)
      (plain : ¬col.grouped ∨ inside = [] → value = cell)
      (child : col.grouped → inside ≠ [] → Project width row cell 0 last inside #[] value)
      (rest : Project width row ts col.stop stop tail (acc ++ ts.extract pos i ++ value) result) :
      Project width row ts pos stop ((i,col)::tail) acc result

private theorem project (ok : select path ts row pos stop cols acc = .ok result)
    (ready : Plan ts width pos cols stop) (valid : row < width) : Project width row ts pos stop cols acc result := by
  cases specs : cols with
  | nil => rw [specs,select] at ok; cases ok; exact .done
  | cons entry tail =>
    rw [specs] at ready ok
    have shorter : tail.length < cols.length := by simp [specs]
    obtain ⟨i,col⟩ := entry
    obtain ⟨_,r,size,next⟩ := ready.first rfl
    have live : row < col.cells.size := by simpa [size] using valid
    have cell := Array.getElem?_eq_getElem live
    rw [select] at ok
    dsimp only at ok
    rw [getElem!_pos col.cells row live] at ok
    by_cases group : col.grouped
    · rw [if_pos group] at ok
      obtain ⟨⟨inside,last⟩,plan,ok⟩ := Vive.Core.Result.bind_ok ok
      have picked := plan_iff.mp plan
      rw [size] at picked
      dsimp only at ok
      by_cases empty : inside = []
      · subst inside
        exact .more r size cell (fun _ => picked) (fun _ => rfl) (by simp)
          (project ok next valid)
      · have keep : ¬inside.isEmpty := by simpa using empty
        rw [if_neg keep] at ok
        obtain ⟨value,chosen,tail⟩ := Vive.Core.Result.bind_ok ok
        have smaller := r.smaller row live
        exact .more r size cell (fun _ => picked) (by simp [group,empty])
          (fun _ _ => project chosen picked valid) (project tail next valid)
    · rw [if_neg group] at ok
      exact .more (inside:=[]) (last:=0) r size cell (by simp [group]) (fun _ => rfl) (by simp)
        (project ok next valid)
termination_by (ts.size,cols.length)
decreasing_by
  all_goals first | exact Prod.Lex.left _ _ smaller | exact Prod.Lex.right _ shorter

private theorem Project.run (p : Project width row ts pos stop cols acc result) :
    select path ts row pos stop cols acc = .ok result := by
  induction p with
  | done => rw [select]; rfl
  | more read size hit plan plain child rest inner further =>
    rename_i ts i col cell inside last value stop tail acc pos result
    rw [select]
    dsimp only
    obtain ⟨live,same⟩ := Array.getElem?_eq_some_iff.mp hit
    rw [getElem!_pos col.cells row live,same]
    split
    · rename_i grouped
      rw [size,plan_iff.mpr (plan grouped)]
      dsimp only [bind,Except.bind]
      split
      · rename_i no
        rw [←plain (.inr (List.isEmpty_iff.mp no))]
        exact further
      · rename_i more
        rw [inner grouped (by simpa using more)]
        exact further
    · rename_i raw
      rw [←plain (.inl raw)]
      exact further

theorem selection (p : Plan ts width pos cols stop) (valid : row < width) :
    select path ts row pos stop cols = .ok result ↔ Project width row ts pos stop cols #[] result :=
  ⟨fun h => project h p valid, Project.run⟩

private theorem cut (ts : Array Token) (before : i ≤ j) :
    ts.toList.drop i = (ts.extract i j).toList ++ ts.toList.drop j := by
  have eq : i + (j-i) = j := by omega
  simpa [List.drop_drop,eq] using (List.take_append_drop (j-i) (ts.toList.drop i)).symm

private theorem later (ts : Array Token) (before : i ≤ j) :
    (ts.toList.drop j).Sublist (ts.toList.drop i) := by
  rw [cut ts before]
  exact List.sublist_append_right ..

private theorem retain {row : Nat} {value cell : Array Token} (r : Read ts (i+1) col) (hit : col.cells[row]? = some cell)
    (inner : value.toList.Sublist cell.toList) :
    (value.toList ++ ts.toList.drop col.stop).Sublist (ts.toList.drop i) := by
  obtain ⟨past,_,_,eq⟩ := r.payload
  have member : cell ∈ col.cells.toList := List.mem_of_getElem? (i:=row) (by simpa using hit)
  have picked : cell.toList.Sublist (ts.extract (i+1+1) (col.stop-1)).toList := by
    rw [←eq]
    exact List.sublist_flatten_of_mem (List.mem_map_of_mem (f:=Array.toList) member)
  refine List.Sublist.trans ?_ (later ts (show i ≤ i+1+1 by omega))
  rw [cut ts (show i+1+1 ≤ col.stop-1 by omega)]
  exact (inner.trans picked).append (later ts (by omega))

/-- Projection preserves exact tokens in order, including their lexical
    sites. It can only remove tokens from the unconsumed suffix. -/
theorem Project.ordered (p : Project width row ts pos stop cols acc result) (source : Plan ts width pos cols stop) :
    result.toList.Sublist (acc.toList ++ ts.toList.drop pos) := by
  induction p with
  | done =>
    rw [Array.toList_append,Array.toList_extract]
    exact (List.take_sublist ..).append_left _
  | more read size hit plan plain child rest inner further =>
    rename_i ts i col cell inside last value stop tail acc pos result
    obtain ⟨before,_,_,next⟩ := source.first rfl
    have selected := retain (value:=value) read hit (by
      by_cases group : col.grouped
      · by_cases empty : inside = []
        · rw [plain (.inr empty)]
          exact List.Sublist.refl _
        · simpa using inner group empty (plan group)
      · rw [plain (.inl group)]
        exact List.Sublist.refl _)
    rw [cut _ before]
    apply (further next).trans
    simp only [Array.toList_append,List.append_assoc]
    exact (selected.append_left _).append_left _

/-- One complete expression consumes exactly the projected tokens of
    its own destination, with ordinary indexed arguments marked. -/
def Operand (src : Cursor) (width : Nat) (cols : Columns) (stop row : Nat) (s : Cursor) (e : Expr) (t : Cursor) :=
  ∃ raw, Project width row src.tokens src.pos stop cols #[] raw ∧
    Reads Frame.resultOperand {s with tokens := Frame.Logical.markedInputs raw, pos := 0} e t ∧
    t.pos+1 = (Frame.Logical.markedInputs raw).size

theorem operand_iff (plan : Plan src.tokens width src.pos cols stop) (valid : row < width) :
    Reads (Frame.TupleColumns.operand src cols stop row) s e t ↔ Operand src width cols stop row s e t := by
  simp [Frame.TupleColumns.operand,Operand,reads_ite,Frames.lift_iff,selection plan valid,and_assoc]
  simp [←and_assoc]

def Operands (src : Cursor) (width : Nat) (cols : Columns) (stop : Nat) :
    List Nat → Cursor → Array Expr → Array Expr → Cursor → Prop
  | [], s, acc, result, t => acc = result ∧ s = t
  | row :: rest, s, acc, result, t =>
    ∃ e u, Operand src width cols stop row s e u ∧ Operands src width cols stop rest u (acc.push e) result t

private theorem read_rows {indices : List Nat} (plan : Plan src.tokens width src.pos cols stop)
    (valid : ∀ i ∈ indices, i < width) :
    Reads (indices.foldlM (fun (a : Array Expr) i => a.push <$> Frame.TupleColumns.operand src cols stop i) acc) s values t ↔
      Operands src width cols stop indices s acc values t := by
  induction indices generalizing s acc with
  | nil => simp [Operands]
  | cons i more ih =>
    rw [List.foldlM_cons]
    have here := valid i (.head _)
    have rest : ∀ j ∈ more, j < width := fun _ h => valid _ (.tail _ h)
    simp [Operands,operand_iff plan here,ih rest,and_assoc]

/-- Parsing a tuple visits every destination exactly once in order.
    Expressions use the selected tokens and the final cursor resumes
    on the original stream at its first terminal. -/
theorem each_iff :
    Reads (Frame.eachOperands? width) src (some values) t ↔
      2 ≤ width ∧ ∃ cols stop, Plan src.tokens width src.pos cols stop ∧ cols ≠ [] ∧
        ∃ last, Operands src width cols stop (List.range width) src #[] values last ∧
          {last with tokens := src.tokens, pos := stop} = t := by
  simp [Frame.eachOperands?,reads_ite,Frames.lift_iff,Prod.exists,plan_iff,and_assoc,←List.range_eq_range']
  intro _
  have valid : ∀ i ∈ List.range width, i < width := fun _ h => List.mem_range.mp h
  constructor
  · rintro ⟨cols,stop,p,nonempty,_,u,reads,same,rfl⟩
    exact ⟨cols,stop,p,nonempty,u,(read_rows p valid).mp reads,same⟩
  · rintro ⟨cols,stop,p,nonempty,u,rows,same⟩
    exact ⟨cols,stop,p,nonempty,values,u,(read_rows p valid).mpr rows,same,rfl⟩

private theorem Operands.size (r : Operands src width cols stop rows s acc result t) :
    result.size = acc.size + rows.length := by
  induction rows generalizing s acc with
  | nil => simp [Operands] at r; simp [r.1]
  | cons row rest ih =>
    obtain ⟨value,u,_,tail⟩ := r
    rw [ih tail]
    simp [Nat.add_comm,Nat.add_left_comm]

theorem each_size (read : Reads (Frame.eachOperands? width) src (some values) t) : values.size = width := by
  obtain ⟨_,_,_,_,_,_,items,_⟩ := each_iff.mp read
  simpa using items.size

end ViveProofs.Parser.Layout.TupleColumns
