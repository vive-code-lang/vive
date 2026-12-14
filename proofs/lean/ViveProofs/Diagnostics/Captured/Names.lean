-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Captured.Identity
import ViveProofs.Diagnostics.Captured.Rebound
import ViveProofs.CoreSyntax.Linked.Renames
import ViveProofs.CoreSyntax.Linked.Ordinary

/-! Locate original procedure declarations and rows before import alias substitution. -/
namespace ViveProofs.Diagnostics.Captured
open Vive.Core

open Vive.Source (Declaration Module FileNames)
open ViveProofs.CoreSyntax.Layouts (Matches)
open CoreSyntax.Linked (Physical)

private theorem plain (w : String) (ws : List String) :
    Physical (w :: ws) ↔ w = "proc" ∨ (w = "private" ∨ w = "policy") ∧ ws.head? = some "proc" := by
  constructor
  · intro h; cases h <;> simp
  · rintro (rfl|⟨h,tail⟩)
    · exact .exported
    cases ws with
    | nil => contradiction
    | cons x xs =>
      cases Option.some.inj tail
      rcases h with rfl|rfl
      · exact .local_
      · exact .policy

private theorem unchanged (w : String) (ws : List String) (ne : w ≠ k) :
    (ws.set ((w :: ws).idxOf k) name).head? = ws.head? := by
  have h : (w == k) = false := by simp [ne]
  rw [List.idxOf_cons,h]
  cases ws <;> rfl

private theorem restore {ws : List String} (key : k ≠ "private" ∧ k ≠ "policy")
    (now : Physical (ws.set (ws.idxOf k + 1) name)) : Physical ws := by
  cases ws with
  | nil => cases now
  | cons w ws =>
    change Physical (w :: ws.set ((w :: ws).idxOf k) name) at now
    rw [plain] at now ⊢
    rcases now with h | ⟨head,tail⟩
    · exact .inl h
    have ne : w ≠ k := by rcases head with rfl|rfl <;> simp_all [Ne.symm key.1,Ne.symm key.2]
    exact .inr ⟨head,(unchanged w ws ne).symm.trans tail⟩

private theorem renamed {d : Declaration} (h : Physical (d.renameProcedure sym).header.words) : Physical d.header.words :=
  restore (by split <;> simp) h

structure Row (initial linked : Vive.Source.Line) : Prop where
  number : linked.number = initial.number
  file : linked.file = initial.file
  kept : Same initial.words linked.words

theorem Row.refl (l : Vive.Source.Line) : Row l l := ⟨rfl,rfl,.refl _⟩

theorem Row.trans (a : Row src mid) (b : Row mid dst) : Row src dst :=
  ⟨b.number.trans a.number,b.file.trans a.file,a.kept.trans b.kept⟩

structure Body (before after_ : Declaration) : Prop where
  form : after_.procedure.isSome → Physical after_.header.words → Physical before.header.words
  header : after_.header.number = before.header.number
  file : after_.header.file = before.header.file
  lines : Matches Row before.body.toList after_.body.toList
  name : Physical before.header.words → SameName before after_
  frame : after_.procedure.map (·.frame) = before.procedure.map (·.frame)
  labels : after_.sourceSlots = before.sourceSlots

theorem Body.refl (d : Declaration) : Body d d := ⟨fun _ h => h,rfl,rfl,.refl Row.refl _,fun _ _ h => h,rfl,rfl⟩

theorem Body.rows (h : Body before after_) (i : Nat) (row : Vive.Source.Line) (hit : after_.body[i]? = some row) :
    ∃ raw, before.body[i]? = some raw ∧ Row raw row := by
  obtain ⟨r,pos,s⟩ := h.lines.index (i := i) (by simpa using hit)
  exact ⟨r,by simpa using pos,s⟩

private theorem late {ws : List String} (now : Physical (ws.set i name)) (hi : 2 ≤ i) : Physical ws := by
  cases i with
  | zero => omega
  | succ j =>
    cases j with
    | zero => omega
    | succ j =>
      cases ws with
      | nil => cases now
      | cons w ws =>
        change Physical (w :: ws.set (j+1) name) at now
        rw [plain] at now ⊢
        cases ws <;> exact now

private theorem callback {resolve : String → Except String String}
    (read : Declaration.mapCallback d resolve = .ok out) :
    (Physical out.header.words → Physical d.header.words) ∧ out.body = d.body ∧
    out.header.file = d.header.file ∧ out.header.number = d.header.number ∧ out.sourceName? = d.sourceName? ∧
    out.procedure = d.procedure ∧ out.sourceSlots = d.sourceSlots := by
  rcases ViveProofs.CoreSyntax.Linked.delegated read with eq | ⟨i,_,_,_,_,_,off,eq⟩
  · subst out
    exact ⟨id,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · subst out
    exact ⟨fun now => late now off,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem rewriteRow (run : FileNames.bindLine calls site resolve = .ok out) : Row site out := by
  obtain ⟨g,rfl⟩ := rebound run
  exact ⟨rfl,rfl,rebind_same site g⟩

private theorem frame (names : FileNames) (d : Declaration) : Body d (names.linkFrame d) := by
  unfold FileNames.linkFrame
  split
  · rename_i n fs shape
    simp only
    split
    · exact .refl _
    · refine ⟨?_,rfl,rfl,(Body.refl d).lines,?_,rfl,rfl⟩
      · intro _ now
        have bad := (plain "frame" _).mp now
        simp at bad
      · intro old
        rw [shape] at old
        have bad := (plain "frame" _).mp old
        simp at bad
  · exact .refl _

private theorem declaration (run : FileNames.linkDeclaration names calls d = .ok out) : Body d out := by
  unfold FileNames.linkDeclaration at run
  dsimp only at run
  split at run
  · cases run; exact frame ..
  split at run
  · cases run
    exact ⟨fun _ h => by have bad := (plain "import" _).mp h; simp at bad,rfl,rfl,(Body.refl d).lines,fun _ _ h => h,rfl,rfl⟩
  split at run
  · cases run
    exact ⟨fun _ h => by have bad := (plain "import" _).mp h; simp at bad,rfl,rfl,(Body.refl d).lines,fun _ _ h => h,rfl,rfl⟩
  split at run
  · rename_i name tail shape
    cases run
    refine ⟨fun _ h => restore (k := "table") (by decide) h,rfl,rfl,(Body.refl d).lines,?_,rfl,rfl⟩
    intro worker
    have proc : d.words.head? = some "proc" := by
      unfold Declaration.words
      generalize d.header.words = ws at worker ⊢
      cases worker <;> rfl
    rw [shape] at proc
    simp at proc
  simp only [pure_bind] at run
  obtain ⟨q,updated,run⟩ := Result.bind_ok run
  obtain ⟨form,original,file,number,name,sig,labels⟩ := callback updated
  obtain ⟨lines,bound,run⟩ := Result.bind_ok run
  have kept : Matches Row d.body.toList lines.toList := by
    rw [←original]
    exact Matches.array (fun _ _ h => rewriteRow h) bound
  obtain ⟨frame,read,run⟩ := Result.bind_ok run
  split at run
  · rename_i p picked
    split at run <;> cases run
    · exact ⟨fun _ => form,number,file,kept,fun _ => SameName.read name sig,congrArg _ sig,labels⟩
    · refine ⟨fun _ h => form (renamed h),number,file,kept,?_,?_,labels⟩
      · intro _
        cases parsed : q.procedure with
        | none => intro n h; simp [Name,Declaration.renameProcedure,parsed] at h
        | some old =>
          simp [Declaration.procedure?,parsed] at read
          cases read
          exact SameName.renamed (sig ▸ parsed) (by simp [name])
      · simp [Declaration.renameProcedure,←sig,Option.map_map,Function.comp_def]
  · rename_i missing
    obtain ⟨site,moved,run⟩ := Result.bind_ok run
    cases run
    have absent : q.procedure = none := by
      cases parsed : q.procedure with
      | none => rfl
      | some old =>
        simp only [Declaration.procedure?,parsed] at read
        exact (missing old (Except.ok.inj read).symm).elim
    have at_ := rewriteRow moved
    exact ⟨fun bad => by simp [absent] at bad,at_.number.trans number,at_.file.trans file,kept,
      fun _ => SameName.read name sig,congrArg _ sig,labels⟩

structure Linked (before after_ : Module) : Prop where
  file : after_.file = before.file
  each : ∀ d ∈ after_.declarations.toList, ∃ raw ∈ before.declarations.toList, Body raw d

theorem Linked.refl (unit : Module) : Linked unit unit := ⟨rfl,fun d m => ⟨d,m,.refl d⟩⟩

theorem link (done : FileNames.link names unit calls = .ok out) : Linked unit out := by
  obtain ⟨file,each⟩ := CoreSyntax.Linked.link_rows done
  refine ⟨file,?_⟩
  intro d member
  obtain ⟨raw,original,run⟩ := each.member member
  exact ⟨raw,original,declaration run⟩

end ViveProofs.Diagnostics.Captured
