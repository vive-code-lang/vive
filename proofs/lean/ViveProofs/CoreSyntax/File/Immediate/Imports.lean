-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Immediate.Site
import ViveProofs.CoreSyntax.File.Mixed

/-! Physical procedures can share a file with multiline import
    declarations. Recover each published non-block declaration from
    a physical header or one member of the authored import group. -/
namespace ViveProofs.CoreSyntax.File.Immediate
open Vive.Source (Declaration FileImport FrameSource)
open Vive.Source.Rows (Row all)
open Vive.Source.Bodies (Context State directive)

inductive Publication (text : String) (ctx : Context) (d : Declaration) : Prop where
  | literal {i : Nat} (index : (all text)[i]? = some r) (pub : Published ctx.calls.nominals (headerAt ctx.file r) d)
  | continued {i : Nat} (index : (all text)[i]? = some r)
      (spans : Continued text r view stop) (pub : Published ctx.calls.nominals (headerAt ctx.file view) d)
  | group {i : Nat} (index : (all text)[i]? = some r)
      (read_ : Import.Read FileImport.declaration ctx.path text r deps skip)
      (member : item ∈ deps.toList)
      (generated : d = {header := ⟨item.line,item.words,ctx.file,1⟩})

private theorem instructions_owner (hit : directive headers ps r cur = some (.instructions d)) : cur = some d := by
  unfold directive at hit
  cases cur <;> simp only [Id.run,pure_bind] at hit
  all_goals repeat' first | split at hit | cases hit
  rfl

private theorem Inventory.event {i : Nat} (h : Inventory (Publication text ctx) s.blocks)
    (empty : ctx.sites = #[])
    (index : (all text)[i]? = some r) (noHeader : ctx.headers[r.number]? = none)
    (noInterface : ctx.interfaces[r.number]? = none)
    (step : Event text ctx r s t skip) : Inventory (Publication text ctx) t.blocks := by
  have pos := (lookup index).2
  cases route : directive ctx.headers ctx.interfaces r s.blocks.current with
  | none =>
    have read_ := (event_iff pos ctx).mpr step
    rw [Context.step,route] at read_
    obtain ⟨_,_,read_⟩ := Vive.Core.Result.bind_ok read_
    obtain ⟨_,physical,read_⟩ := Vive.Core.Result.bind_ok read_
    cases read_
    exact h.next pos.words (fun _ pub => .literal index pub) (File.Block.original physical empty)
  | some k =>
    rw [Event,route] at step
    cases k with
    | logical _ => rw [Logical.registered route] at noHeader; cases noHeader
    | interface _ _ => rw [interface_selected route] at noInterface; cases noInterface
    | continued =>
      obtain ⟨view,stop,spans,_,physical,_⟩ := step
      obtain ⟨blocks,run,rfl⟩ := (physical_iff spans.words ..).mp physical
      exact h.next spans.words (fun _ pub => .continued index spans pub) (File.Block.original run empty)
    | instructions d =>
      dsimp only at step
      split at step
      · contradiction
      rw [step.2.2.1]
      refine ⟨?_,h.result⟩
      intro _ hit
      cases Option.some.inj hit
      exact h.owner d (instructions_owner route)
    | metadata => rw [step.1]; exact h
    | moduleHeader => obtain ⟨_,_,rfl⟩ := step; exact h
    | fileGroup =>
      obtain ⟨deps,_,read_,rfl⟩ := step
      refine ⟨h.owner,?_⟩
      intro d mem single
      simp only [State.append,Array.toList_append,Array.toList_map,List.mem_append] at mem
      rcases mem with old | fresh
      · exact h.result _ old single
      obtain ⟨item,member,rfl⟩ := List.mem_map.mp fresh
      exact .group index read_ member rfl

private theorem Inventory.walk (h : Inventory (Publication text ctx) s.blocks)
    (empty : ctx.sites = #[])
    (noHeader : ∀ n : Nat, ctx.headers[n]? = none) (noInterface : ∀ n : Nat, ctx.interfaces[n]? = none)
    (steps : Walk (all text).toList (Event text ctx) i s t) :
    Inventory (Publication text ctx) t.blocks := by
  induction steps with
  | eof => exact h
  | next hit see _ ih => exact ih (h.event empty (by simpa using hit) (noHeader _) (noInterface _) see)

theorem publication (native : Vive.Source.needsFrameImports text = false) (cache : Original prepared)
    (run : Vive.Source.parseCore text file imports prepared = .ok m)
    (member : d ∈ m.declarations.toList) (single : ¬Block d) :
    Publication text (scope file imports prepared) d := by
  rw [parseCore_unexpanded native cache] at run
  have aligned : Aligned text (prepared.getD {}).interfaces := by
    intro n _ _ hit
    rw [cache.2.2 n] at hit
    cases hit
  obtain ⟨_,_,_,_,doc,steps,_,rfl⟩ := (coreBodies_iff aligned).mp run
  rw [←doc.all] at steps
  have empty : (scope file imports prepared).sites = #[] := by simp [scope,Vive.Source.bodyContext,cache.1]
  exact (Inventory.walk .initial empty cache.2.1 cache.2.2 steps).result d member single

/-- A source witness for the original header, before file linking
    substitutes any paths or procedure identities. -/
inductive ImportAt (text path : String) (ws : List String) : Prop where
  | literal {r : Row} (index : (all text)[r.number-1]? = some r)
      (sentence : Unicode.Sentence r.slice.toString.toList ws)
  | continued {r : Row} (index : (all text)[r.number-1]? = some r)
      (spans : Continued text r view stop) (sentence : Unicode.Sentence view.slice.toString.toList ws)
  | group {r : Row} (index : (all text)[r.number-1]? = some r)
      (read_ : Import.Read FileImport.declaration path text r deps skip)
      (member : item ∈ deps.toList) (encoding : item.words = ws)

theorem Publication.imported (pub : Publication text ctx d) (tag : d.words.head? = some "import") :
    ImportAt text ctx.path d.header.words := by
  have lexical (r : Row) (ready : Published ctx.calls.nominals (headerAt ctx.file r) d) :
      Unicode.Sentence r.slice.toString.toList d.header.words := by
    have eq := ready.stable (by simp [StableTag,Names.Stable]) tag
    have auth : d.header.words = Vive.Source.visibleHeader (written r) := by rw [eq]; rfl
    rw [Header.stable_words auth tag (by simp)]
    exact (Unicode.tokens_iff _).mp rfl
  cases pub with
  | literal index ready =>
    have number := (lookup index).1
    exact .literal (by simpa [number] using index) (lexical _ ready)
  | continued index spans ready =>
    have number := (lookup index).1
    exact .continued (by simpa [number] using index) spans (lexical _ ready)
  | group index read_ member eq =>
    have number := (lookup index).1
    exact .group (by simpa [number] using index) read_ member (by rw [eq]; rfl)

/-- A two-word library header from a group always names the stock
    module. Relative files and aliased modules use a different form. -/
theorem protocol {item : FileImport} {lib : Vive.Std.Library}
    (eq : item.words = ["import",lib.name]) :
    item.protocol? = some lib ∧ item.name = "std." ++ lib.name ∧ item.relative = false := by
  unfold FileImport.words at eq
  cases found : item.protocol? with
  | none => simp [found] at eq
  | some target =>
    have name : target.name = lib.name := by simpa [found] using eq
    have same : target = lib := by cases target <;> cases lib <;> first | rfl | contradiction
    subst target
    unfold FileImport.protocol? at found
    split at found
    · contradiction
    have hit := List.find?_some found
    exact ⟨rfl,eq_of_beq hit,Bool.eq_false_iff.mpr ‹_›⟩

end ViveProofs.CoreSyntax.File.Immediate
