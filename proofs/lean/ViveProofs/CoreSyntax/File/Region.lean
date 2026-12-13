-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Names.Open

/-! The physical region of a procedure or named frame. From its
    opening declaration, every nonempty row up to the first end
    marker is appended, then closing applies the nominal body map. -/
namespace ViveProofs.CoreSyntax.File
open Vive.Source
open Rows (Row)
open Vive.Surface.Frame (TypeNames)

def retained (file : Option String) (rows : List Row) :=
  rows.filterMap fun r => if written r = [] then none else some (lineAt file r)

def addRows (opening : Declaration) (file : Option String) (rows : List Row) :=
  {opening with body := (retained file rows).toArray}

def Unfinished (rows : List Row) := ∀ r ∈ rows, written r ≠ ["end"]

def InProgress (types : TypeNames) (file : Option String) (rows : List Row) (d : Declaration) :=
  ∃ pre head body first, rows = pre ++ head :: body ∧ Names.Started types (headerAt file head) first ∧
    Unfinished body ∧ d = addRows first file body

def Region (types : TypeNames) (file : Option String) (rows : List Row) (d : Declaration) :=
  ∃ pre head body last rest first, rows = pre ++ head :: (body ++ last :: rest) ∧
    Names.Started types (headerAt file head) first ∧ Unfinished body ∧ written last = ["end"] ∧
    d = types.coreBody (addRows first file body)

theorem Region.append (h : Region types file rows d) (extra : List Row) : Region types file (rows ++ extra) d := by
  obtain ⟨pre,head,body,last,rest,first,rfl,start,span,en,done⟩ := h
  exact ⟨pre,head,body,last,rest++extra,first,by simp,start,span,en,done⟩

theorem InProgress.first (h : Names.Started types (headerAt file r) d) : InProgress types file (seen ++ [r]) d := by
  refine ⟨seen,r,[],d,rfl,h,by simp [Unfinished],?_⟩
  change d = {d with body := #[]}
  rw [←h.empty]

theorem Unfinished.admit (old : Unfinished body) (more : written r ≠ ["end"]) : Unfinished (body ++ [r]) := by
  intro x at_
  rcases List.mem_append.mp at_ with old_ | last
  · exact old _ old_
  · rwa [List.mem_singleton.mp last]

theorem InProgress.blank (h : InProgress types file seen d) (empty : written r = []) :
    InProgress types file (seen ++ [r]) d := by
  obtain ⟨pre,head,body,first,rfl,start,span,rfl⟩ := h
  exact ⟨pre,head,body++[r],first,by simp,start,span.admit (by simp [empty]),by simp [addRows,retained,empty]⟩

theorem InProgress.extended (h : InProgress types file seen d) (full : written r ≠ []) (within : written r ≠ ["end"]) :
    InProgress types file (seen ++ [r]) (File.extended d (lineAt file r)) := by
  obtain ⟨pre,head,body,first,rfl,start,span,rfl⟩ := h
  exact ⟨pre,head,body++[r],first,by simp,start,span.admit within,by simp [addRows,retained,full,File.extended]⟩

theorem InProgress.closed (h : InProgress types file seen d) (close : written r = ["end"]) :
    Region types file (seen ++ [r]) (types.coreBody d) := by
  obtain ⟨pre,head,body,first,rfl,start,span,rfl⟩ := h
  exact ⟨pre,head,body,r,[],first,by simp,start,span,close,rfl⟩

private structure History (types : TypeNames) (file : Option String) (seen : List Row) (s : Blocks.State) : Prop where
  current : ∀ d, s.current = some d → NamedBlock d →
    InProgress types file seen d
  complete : ∀ d ∈ s.result.declarations.toList, NamedBlock d → Region types file seen d

private theorem History.step (h : History types file seen s) (auth : Authored text r)
    (next : s.read types file r = .ok t) : History types file (seen ++ [r]) t := by
  have old (d) (mem : d ∈ s.result.declarations.toList) (p : NamedBlock d) := (h.complete d mem p).append [r]
  have next := ((readRow_iff s).mp next).2
  obtain ⟨ws,words,eq⟩ := (line_iff (current := s.current) (file := file) auth).mp rfl
  rw [eq] at next
  unfold Blocks.State.add at next
  by_cases blank : ws = []
  · simp only [located,Line.words,Instruction.words,blank,List.isEmpty_nil,if_true,pure,Except.pure,Except.ok.injEq] at next
    subst t
    refine ⟨?_,old⟩
    intro d owner p
    rw [owner] at words
    exact (h.current d owner p).blank ((words.named p).trans blank)
  have filled : (located file r ws).words.isEmpty = false := by change ws.isEmpty = false; simpa
  simp only [filled,Bool.false_eq_true,if_false] at next
  cases cur : s.current with
  | none =>
    rw [cur] at words next
    rw [←words.start] at next
    simp only [pure_bind,bind_pure] at next
    have begin_ := Names.admits cur (line := headerAt file r) next
    refine ⟨?_,fun d mem p => old d (begin_.members d mem p) p⟩
    intro d owner p
    exact InProgress.first (begin_.owner d owner p)
  | some active =>
    rw [cur] at words next
    simp only [beq_iff_eq] at next
    change (if ws = ["end"] then _ else _) = _ at next
    split at next
    · rename_i marker
      obtain ⟨_,done,end_⟩ := Vive.Core.Result.bind_ok next
      cases end_
      refine ⟨by simp,?_⟩
      intro d present isProc
      rcases finish_named done present isProc with prior | rfl
      · exact old d prior isProc
      · have p := (Names.named types active).mp isProc
        exact (h.current _ cur p).closed ((words.named p).trans marker)
    · rename_i within
      cases next
      refine ⟨?_,old⟩
      intro d owner isProc
      cases Option.some.inj owner
      have proc : NamedBlock active := isProc
      have written_ := words.named proc
      subst ws
      exact (h.current _ cur proc).extended blank within

private theorem History.read (h : History ctx.calls.nominals ctx.file seen s) (empty : ctx.sites = #[]) (all : ∀r ∈ rows, Authored text r)
    (run : Read (Block ctx) rows s t) : History ctx.calls.nominals ctx.file (seen ++ rows) t := by
  induction run generalizing seen with
  | done => simpa
  | more step _ ih =>
    simp only [List.forall_mem_cons] at all
    simpa using ih (h.step all.1 (step.original empty)) all.2

theorem named_region (physical : direct text) (cache : Original prepared?)
    (read : Vive.Source.parseCore text file imports prepared? = .ok m)
    (member : d ∈ m.declarations.toList) (proc : NamedBlock d) :
    ∃ rows stop, Document text rows stop ∧ Region (scope file imports prepared?).calls.nominals file rows d := by
  obtain ⟨rows,stop,doc⟩ := Document.exists text
  obtain ⟨_,b,steps,_,rfl⟩ := (parseCore_plain physical cache doc).mp read
  let ctx := scope file imports prepared?
  have init shapes : History ctx.calls.nominals ctx.file [] (initial file shapes) := ⟨by simp [initial],by simp [initial]⟩
  have empty : ctx.sites = #[] := by simp [ctx,scope,Vive.Source.bodyContext,cache.1]
  exact ⟨rows,stop,doc,((init _).read empty (Stream.authored doc (Text.Suffix.start text)) steps).complete d member proc⟩

end ViveProofs.CoreSyntax.File

