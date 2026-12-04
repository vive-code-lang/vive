-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Allocation.Branch
import ViveProofs.Effects.Package.Grants.Parser

/-! Every procedure in a parsed package module carries zero or
    two exits. Each designated live list is distinct and covers
    every constructor payload name. -/
namespace ViveProofs.Effects.Package.Allocation.Exits
open Vive.Surface Vive.Surface.Package
open ViveProofs.Parser.Declarations (Covers)
open Vive.Core.Result (bind_ok)

open ViveProofs.Parser.Declarations (Exits Call Body completeBodies PackageExits)

def Describes (e : ExitDecl) (k : String) := e.edge.text = k ∧ Covers e.live e.payload

inductive Formed : Array ExitDecl → Prop
  | absent : Formed #[]
  | pair (yes : Describes a "ok") (no : Describes b "err") (both : xs = #[a,b] ∨ xs = #[b,a]) : Formed xs

theorem Formed.complete (h : Formed xs) : CompleteExits xs := by
  cases h with
  | absent => simp [CompleteExits]
  | pair yes no both =>
    rcases both with rfl|rfl <;> simp [CompleteExits,yes.2,no.2]

theorem read_exits (h : Exits s xs t) : Formed xs := by
  cases h with
  | omitted => exact .absent
  | pair _ a _ b diff =>
    rcases a.edge with l|l <;> rcases b.edge with r|r
    · exact (diff (l.trans r.symm)).elim
    · exact .pair ⟨l,a.coverage⟩ ⟨r,b.coverage⟩ (.inl rfl)
    · exact .pair ⟨r,b.coverage⟩ ⟨l,a.coverage⟩ (.inr rfl)
    · exact (diff (l.trans r.symm)).elim

theorem package_exits (h : PackageExits role s xs t) : Formed xs := by
  cases h with
  | source => exact .absent
  | package _ read => exact read_exits read

theorem from_call (read : Call completeBodies pub idx role s f t) : Formed f.exits := by
  cases read with
  | redirect _ tail =>
    cases tail with
    | operation _ _ _ _ decl => rw [decl.2]; exact .absent
    | forwarding => exact .absent
  | lexical _ _ _ tail =>
    cases tail with
    | body _ _ _ _ decl => rw [decl.2];exact .absent
  | value body =>
    obtain ⟨_,_,_,⟨_,_,_,_,exits,_⟩,ending⟩ := body
    cases ending <;> exact package_exits exits

private def Declared : DeclValue → Prop
  | .function f => Formed f.exits
  | _ => True

private theorem from_body (body : Body completeBodies path role pub idx s v t) : Declared v.2.1 := by
  cases body with
  | nominal _ _ decl => cases decl <;> rename_i form <;> cases form <;> simp [Declared]
  | implementation _ decl => cases decl; simp [Declared,ViveProofs.Parser.Frames.project,Formed.absent]
  | projection _ decl => cases decl; simp [Declared,ViveProofs.Parser.Frames.project,Formed.absent]
  | frame _ decl => cases decl; simp [Declared,ViveProofs.Parser.Frames.project,Formed.absent]
  | callable _ _ read => exact from_call read

theorem parsed (read : Manifest.Read body file path text u) (mem : d ∈ u.declarations) (decl : d.value = .function f) :
    Formed f.exits := by
  have clean : Declared d.value := by
    obtain ⟨_,_,_,_,it⟩ := Grants.item read mem
    exact from_body it
  rw [decl] at clean
  exact clean

end ViveProofs.Effects.Package.Allocation.Exits
