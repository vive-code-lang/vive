-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Layout.Representation.Frontend
import ViveProofs.Effects.Link.Directory.Inventory

/-! Every authored record and sum has a nonempty list of fields
    or alternatives. Linking preserves those list sizes. -/
namespace ViveProofs.Surface.Layout.Representation
open Vive.Surface Vive.Surface.Layout Vive.Surface.Layout.Values Order

open Effects
open Environment.Declarations (Value Group value group groups)
open Link (Documents)
open Link.Directory (catalogue)
open ViveProofs.Parser.Declarations (completeBodies)

def NonemptyDecl : DeclValue → Prop
  | .record fs => 0 < fs.size
  | .sum vs => 0 < vs.size
  | _ => True

def NonemptyValue : Value → Prop
  | .record _ fs => 0 < fs.size
  | .sum _ vs => 0 < vs.size
  | _ => True

def NonemptyGroup (g : Group) := ∀ v ∈ g.values, NonemptyValue v

def NonemptyGraph (g : ModuleGraph) := ∀ u ∈ g.modules, ∀ d ∈ u.parsed.declarations, NonemptyDecl d.value

theorem parsed (item : ViveProofs.Parser.Declarations.Item completeBodies path role s d t) : NonemptyDecl d.value := by
  obtain ⟨vis,body⟩ := item
  cases body with
  | nominal _ _ read =>
    cases read with
    | domain r => cases r <;> trivial
    | resource r => cases r;trivial
    | record r => cases r with | defined _ nz => exact List.length_pos_iff.mpr nz
    | sum r => cases r with | defined _ nz => exact List.length_pos_iff.mpr nz
  | implementation _ r => cases r;trivial
  | projection _ r => cases r;trivial
  | frame _ r => cases r;trivial
  | callable _ _ _ => trivial

theorem document_data (docs : Documents graph) : NonemptyGraph graph := by
  intro u here d hit
  obtain ⟨_,doc⟩ := docs.syntax_ _ here
  obtain ⟨_,_,_,_,_,item⟩ := doc.member hit
  exact parsed item

theorem expanded (docs : Documents graph) (run : Expanded graph provider options units) :
    NonemptyGraph {graph with modules := units} := by
  intro v hit d seen
  obtain ⟨u,mem,same⟩ := run.source hit
  rcases same.source d seen with old|⟨_,_,_,_,_,_,_,fn,_⟩
  · exact document_data docs u mem d old
  rw [fn];trivial

theorem has_data (row : NonemptyDecl d.value) (pick : value d = some v) : NonemptyValue v := by
  cases eq : d.value <;> simp [value,eq] at pick
  all_goals subst v; simp [eq,NonemptyDecl,NonemptyValue] at row ⊢ <;> assumption

theorem label (input : NonemptyValue v) : NonemptyValue (Link.Directory.relabel g u v) := by
  cases v <;> simp [NonemptyValue,Link.Directory.relabel] at input ⊢ <;> assumption

theorem all_groups (data : NonemptyGraph g) : ∀ group ∈ catalogue g, NonemptyGroup group := by
  intro grp mem v item
  obtain ⟨u,here,rfl⟩ := List.mem_map.mp mem
  obtain ⟨d,hit,store⟩ := List.mem_filterMap.mp item
  have read := data u (Array.mem_toList.mp here) d (Array.mem_toList.mp hit)
  unfold Link.Directory.stored at store
  split at store
  · obtain ⟨orig,pick,rfl⟩ := Option.map_eq_some.mp store
    exact label (has_data read pick)
  · exact has_data read store

theorem linked (docs : Documents graph) (run : Frontend.admit graph provider opts = .ok front)
    (ordinary : front.operations = none) : ∀ g ∈ groups front.linked.units, NonemptyGroup g := by
  obtain ⟨us,linked,exp,join,_,units,_⟩ := prepared_units run ordinary
  rw [units,Link.Directory.linked (docs.expanded exp) join]
  exact all_groups (expanded docs exp)

end ViveProofs.Surface.Layout.Representation
