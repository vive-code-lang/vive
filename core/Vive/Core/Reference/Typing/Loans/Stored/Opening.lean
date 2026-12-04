-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Loans.Stored.Carriers

/-! A consuming match projects its tagged payload and an unpack
    projects its record fields. Each emitted descriptor is a member
    of that same payload, still attached to the named loan. -/
namespace Vive.Core.Reference.Typed.Loans.Stored
open Typing
open FrameOccupancy.Composition (Attached source_slot)
variable {g : Env} {f : Frame} {s : Slots} {i j owner : Nat} {ids : List Nat}

inductive Opens : Op → Nat → List Nat → Prop
  | record : Opens (.unpack a fields) a fields
  | variant : Opens (.caseOf a t fields false) a fields

private theorem variant (read : variantAt s i false = .ok (active,vs)) :
    ∃ code, s[i]! = some (.record (.word code :: vs)) := by
  obtain ⟨root,found,done⟩ := Result.bind_ok read
  simp only [Bool.false_eq_true,↓reduceIte,pure_bind] at done
  split at done <;> try contradiction
  cases done
  exact ⟨_,source_slot found⟩

theorem Opens.payload (opening : Opens op owner ids) (run : runOp policy s m op = .ok out) (ok : out.ok) :
    ∃ all fields, s[owner]! = some (.record all) ∧ fields ⊆ all ∧
      out.slots = (ids.zip fields).foldl (putField id) (s.set! owner none) := by
  cases opening with
  | record =>
    obtain ⟨_,source,done⟩ := Result.bind_ok run
    split at done <;> try contradiction
    cases done
    exact ⟨_,_,source_slot source,fun _ h => h,rfl⟩
  | variant =>
    obtain ⟨⟨_,fields⟩,read,done⟩ := Result.bind_ok run
    dsimp only at done
    split at done <;> cases done <;> try contradiction
    obtain ⟨tag,source⟩ := Stored.variant read
    exact ⟨_,fields,source,fun _ h => .tail _ h,rfl⟩

private theorem inherited (x : (s.set! owner none)[i]! = some v) : i ≠ owner ∧ s[i]! = some v := by
  have eq := Ownership.move_at s [owner] i
  change (s.set! owner none)[i]! = _ at eq
  rw [eq] at x
  split at x <;> try contradiction
  rename_i no
  exact ⟨by simpa using no,x⟩

theorem Opens.erased (opening : Opens op owner ids) (run : runOp policy s m op = .ok out)
    (shape : Shape g op) (ok : out.ok) : out.slots[owner]! = none := by
  have distinct : (owner :: ids).Nodup := by cases opening <;> exact shape.1
  obtain ⟨_,_,_,_,eq⟩ := opening.payload run ok
  cases held : out.slots[owner]!
  · rfl
  rw [eq] at held
  obtain prior | ⟨_,member,_⟩ := opened id held
  · exact ((inherited prior).1 rfl).elim
  exact ((List.nodup_cons.mp distinct).1 (List.of_mem_zip member).1).elim

theorem Opens.product (opening : Opens op owner ids) (rule : Rule g f op) : Product g f owner ids false := by
  cases opening <;> exact rule.reads.2.2.2

theorem Opens.keeps (opening : Opens op owner ids) (rule : Rule g f op) (origin : g.roots owner = some src)
    (run : runOp policy s m op = .ok out) : Retains g s out.slots src.roots := by
  intro j mem read
  have keep := ((opening.product rule _ (Option.mem_toList.mpr origin)).1 j mem).2
  have free : ¬Changes op j := by cases opening <;> simpa [Changes,Issues,Captures,Closes] using keep
  simp only [CallInventory.value_eq_join,physical j (rule.keeps read run free) run]

theorem Opens.attached (opening : Opens op owner ids) (rule : Rule g f op)
    (carriers : Carriers names g f s) (track : tracks names (g.ty owner))
    (origin : g.roots owner = some (.exact j none)) (parent : readType (g.ty j))
    (run : runOp policy s m op = .ok out) (ok : out.ok)
    (empty : s[i]! = none) (held : out.slots[i]! = some v) : Attached s[j]! v := by
  have slot := (opening.product rule _ (Option.mem_toList.mpr origin)).2.1 rfl
  obtain ⟨all,fields,source,subset,eq⟩ := opening.payload run ok
  have asset := carriers owner track j parent origin slot _ source
  rw [eq] at held
  obtain old | ⟨u,pos,rfl⟩ := opened id held
  · have bad := (inherited old).2
    rw [empty] at bad
    contradiction
  exact asset.field (subset (List.of_mem_zip pos).2)

theorem Opens.links [Resources] (opening : Opens op owner ids) (rule : Rule g f op)
    (normal : partitioned g op = false) (links : Links g f s) (carriers : Carriers names g f s)
    (track : tracks names (g.ty owner)) (origin : g.roots owner = some (.exact j none)) (parent : readType (g.ty j))
    (frame : Realizes g f s) (next : Realizes g post out.slots) (kept : KeptNames g s out.slots)
    (run : runOp policy s m op = .ok out) (ok : out.ok) :
    Links g (result g f op true) out.slots := by
  intro i kind ne
  have sep : Independent g op := fun _ _ => normal
  by_cases issue : Issues op i
  · have empty : s[i]! = none := by
      have no := frame.presence (b:=false) (rule.creation sep kind issue).2
      simpa using no
    have src : writeRoots g op i = some (.exact j none) := by
      cases opening <;> simp [writeRoots,read_loan kind,origin]
    have derived : Derived g s out.slots [j] i := by
      intro base support value present
      have held := opening.attached rule carriers track origin parent run ok empty present
      obtain ⟨prev,old,path⟩ := held.path (shaped kind ((next.slot i).typed _ present))
      exact projected ((support j (.head _)).2 parent _ old) path
    have from_ := ((rule.reads.2.1 _ issue.port).2 rfl _ (Option.mem_toList.mpr src)).1
    exact links.publish kept (opening.keeps rule origin run) derived from_
      (rule.published sep kind issue src ne) kind ne
  exact links.inherited rule sep run issue kind ne

end Vive.Core.Reference.Typed.Loans.Stored
