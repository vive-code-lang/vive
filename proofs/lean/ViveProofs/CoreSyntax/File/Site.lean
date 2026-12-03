-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Names.Open

/-! The authored interval of a procedure. The body consists of all
    nonempty tokenized rows after its header and before the first
    standalone end marker. Blank lines and comments keep their source
    positions while contributing no instruction. -/
namespace ViveProofs.CoreSyntax.File
open Vive.Source
open Rows (Row)
open Vive.Surface.Frame (TypeNames)

def retained (file : Option String) (rows : List Row) :=
  rows.filterMap fun r => if written r = [] then none else some (lineAt file r)

structure Interval (file : Option String) (head : Row) (body : List Row) (d : Declaration) : Prop where
  opening : d.header = lineAt file head
  declared : ∃ p, d.procedure = some p ∧ Header.Declared (written head) p
  noEnd : ∀ r ∈ body, written r ≠ ["end"]
  instructions : d.body.toList = retained file body
  sourceName : d.sourceName? = none

def Pending (file : Option String) (seen : List Row) (d : Declaration) :=
  ∃ pre head body, seen = pre ++ head :: body ∧ Interval file head body d

def Site (file : Option String) (rows : List Row) (d : Declaration) :=
  ∃ pre head body last rest, rows = pre ++ head :: (body ++ last :: rest) ∧
    Interval file head body d ∧ written last = ["end"]

theorem Pending.first (h : Declared (lineAt file r) d) : Pending file (seen ++ [r]) d := by
  obtain ⟨p,rfl,parsed⟩ := h
  exact ⟨seen,r,[],rfl,rfl,⟨p,rfl,parsed⟩,by simp,rfl,rfl⟩

private theorem more_body {row : Row} (parts : ∀ r ∈ body, written r ≠ ["end"]) (last : written row ≠ ["end"]) :
    ∀ r ∈ body ++ [row], written r ≠ ["end"] := by
  intro r m
  rcases List.mem_append.mp m with m | m
  · exact parts r m
  · rwa [List.mem_singleton.mp m]

theorem Pending.blank (h : Pending file seen d) (empty : written r = []) : Pending file (seen ++ [r]) d := by
  obtain ⟨pre,head,body,rfl,opening,declared,noEnd,words,src⟩ := h
  exact ⟨pre,head,body++[r],by simp,opening,declared,more_body noEnd (by simp [empty]),by simpa [retained,empty] using words,src⟩

theorem Pending.extended (h : Pending file seen d) (full : written r ≠ []) (within : written r ≠ ["end"]) :
    Pending file (seen ++ [r]) (File.extended d (lineAt file r)) := by
  obtain ⟨pre,head,body,rfl,opening,declared,noEnd,words,src⟩ := h
  refine ⟨pre,head,body++[r],by simp,opening,declared,?_,?_,src⟩
  · exact more_body noEnd within
  · simp [File.extended,retained,words,full]

theorem Pending.closed (h : Pending file seen d) (close : written r = ["end"]) : Site file (seen ++ [r]) d := by
  obtain ⟨pre,head,body,rfl,i⟩ := h
  exact ⟨pre,head,body,r,[],by simp,i,close⟩

theorem Site.append (h : Site file rows d) (extra : List Row) : Site file (rows ++ extra) d := by
  obtain ⟨pre,head,body,last,rest,rfl,i,marker⟩ := h
  exact ⟨pre,head,body,last,rest++extra,by simp,i,marker⟩

def NamedSite (types : TypeNames) (file : Option String) (rows : List Row) (d : Declaration) :=
  ∃ raw, Site file rows raw ∧ types.coreBody (types.declaration raw) = d

theorem NamedSite.append (h : NamedSite types file rows d) (extra : List Row) : NamedSite types file (rows ++ extra) d := by
  obtain ⟨raw,site,subst⟩ := h
  exact ⟨raw,site.append extra,subst⟩

theorem Pending.signature (h : Pending file seen d) : ∃ p, d.procedure = some p := by
  obtain ⟨_,_,_,_,i⟩ := h
  obtain ⟨p,parsed,_⟩ := i.declared
  exact ⟨p,parsed⟩

private structure History (types : TypeNames) (file : Option String) (seen : List Row) (s : Blocks.State) : Prop where
  current : ∀ d, s.current = some d → ProcedureBlock d →
    ∃ raw, Pending file seen raw ∧ types.declaration raw = d
  complete : ∀ d ∈ s.result.declarations.toList, ProcedureBlock d → NamedSite types file seen d

private theorem History.step (h : History types file seen s) (auth : Authored text r)
    (next : s.read types file r = .ok t) : History types file (seen ++ [r]) t := by
  have old (d) (mem : d ∈ s.result.declarations.toList) (p : ProcedureBlock d) := (h.complete d mem p).append [r]
  unfold Blocks.State.read at next
  obtain ⟨ws,words,eq⟩ := (line_iff (current := s.current) (file := file) auth).mp rfl
  rw [eq] at next
  unfold Blocks.State.add at next
  by_cases blank : ws = []
  · simp only [located,Line.words,Instruction.words,blank,List.isEmpty_nil,if_true,pure,Except.pure,Except.ok.injEq] at next
    subst t
    refine ⟨?_,old⟩
    intro d owner p
    rw [owner] at words
    obtain ⟨raw,seen_,subst⟩ := h.current d owner p
    exact ⟨raw,seen_.blank ((words.body p).trans blank),subst⟩
  have filled : (located file r ws).words.isEmpty = false := by change ws.isEmpty = false; simpa
  simp only [filled,Bool.false_eq_true,if_false] at next
  cases cur : s.current with
  | none =>
    rw [cur] at words next
    rw [←words.start] at next
    simp only [pure_bind,bind_pure] at next
    have begin_ := Names.opening cur (line := lineAt file r) next
    refine ⟨?_,fun d mem p => old d (begin_.members d mem p) p⟩
    intro d owner p
    obtain ⟨raw,decl,subst⟩ := begin_.owner d owner p
    exact ⟨raw,Pending.first decl,subst⟩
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
      rcases finish_members done present isProc with prior | rfl
      · exact old d prior isProc
      · have p := (Names.block types active).mp isProc
        obtain ⟨raw,site,subst⟩ := h.current _ cur p
        exact ⟨raw,site.closed ((words.body p).trans marker),by rw [subst]⟩
    · rename_i within
      cases next
      refine ⟨?_,old⟩
      intro d owner isProc
      cases Option.some.inj owner
      have proc : ProcedureBlock active := isProc
      have written_ := words.body proc
      subst ws
      obtain ⟨raw,site,subst⟩ := h.current _ cur proc
      obtain ⟨p,sig⟩ := site.signature
      exact ⟨_,site.extended blank within,(Names.extends_body types sig).trans (by rw [subst]; rfl)⟩

private theorem History.read (h : History ctx.calls.nominals ctx.file seen s) (all : ∀r ∈ rows, Authored text r)
    (run : Read (Block ctx) rows s t) : History ctx.calls.nominals ctx.file (seen ++ rows) t := by
  induction run generalizing seen with
  | done => simpa
  | more step _ ih =>
    simp only [List.forall_mem_cons] at all
    simpa using ih (h.step all.1 step) all.2

theorem procedure_named (physical : direct text) (cache : Original prepared?)
    (read : Vive.Source.parseCore text file imports prepared? = .ok m)
    (member : d ∈ m.declarations.toList) (proc : ProcedureBlock d) :
    ∃ rows stop, Document text rows stop ∧ NamedSite (scope file imports prepared?).calls.nominals file rows d := by
  obtain ⟨rows,stop,doc⟩ := Document.exists text
  obtain ⟨b,steps,_,rfl⟩ := (parseCore_plain physical cache doc).mp read
  let ctx := scope file imports prepared?
  have init : History ctx.calls.nominals ctx.file [] (initial file imports.shapes) := ⟨by simp [initial],by simp [initial]⟩
  exact ⟨rows,stop,doc,(init.read (Stream.authored doc (Text.Suffix.start text)) steps).complete d member proc⟩

theorem procedure_site (format : standalone text) (read : Vive.Source.parse text file = .ok m)
    (member : d ∈ m.declarations.toList) (proc : ProcedureBlock d) :
    ∃ rows stop, Document text rows stop ∧ Site file rows d := by
  have physical := (parse_iff format).mp read
  have direct_ := (Bool.and_eq_true_iff.mp format).2
  obtain ⟨rows,stop,doc,raw,site,eq⟩ := procedure_named direct_ Original.none ((source_iff direct_).mpr physical) member proc
  change raw = d at eq
  exact ⟨rows,stop,doc,eq ▸ site⟩

end ViveProofs.CoreSyntax.File

