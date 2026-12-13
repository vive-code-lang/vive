-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Names.Open

/-! The physical region of a procedure or named frame. From its
    opening declaration, retain every nonempty row before the
    first dedent of a layout or the first instruction marker. -/
namespace ViveProofs.CoreSyntax.File
open Vive.Source
open Rows (Row)
open Vive.Surface.Frame (TypeNames)

def retained (file : Option String) (rows : List Row) :=
  rows.filterMap fun r => if written r = [] then none else some (lineAt file r)

def addRows (opening : Declaration) (file : Option String) (rows : List Row) :=
  {opening with body := (retained file rows).toArray}

def Unfinished (rows : List Row) := ∀ r ∈ rows, written r ≠ ["end"]

/-- Every earlier row continues the layout. Only the pending suffix
    is still waiting for the reader to test the boundary. -/
def Earlier (pending rows : List Row) :=
  ∃ lead, rows = lead ++ pending ∧ ∀ r ∈ lead, Blocks.frameEnd r = false

theorem Earlier.extend (h : Earlier [] rows) (r : Row) : Earlier [r] (rows ++ [r]) := by
  simpa [Earlier] using h

theorem Earlier.open_ (h : Earlier [r] rows) (more : Blocks.frameEnd r = false) : Earlier [] rows := by
  obtain ⟨lead,rfl,inside⟩ := h
  refine ⟨lead++[r],by simp,?_⟩
  intro x mem
  rcases List.mem_append.mp mem with prev | cur
  · exact inside _ prev
  · rwa [List.mem_singleton.mp cur]

def Boundary (first : Declaration) (rows rest : List Row) :=
  if first.words.head? = some "frame" then ∃ last, Earlier [last] rows ∧ Blocks.frameEnd last
  else ∃ last tail, rest = last :: tail ∧ written last = ["end"]

theorem Boundary.append (end_ : Boundary d rows rest) (extra : List Row) : Boundary d rows (rest ++ extra) := by
  unfold Boundary at *
  split
  · simpa [*] using end_
  · rename_i other
    rw [if_neg other] at end_
    obtain ⟨last,tail,rfl,marker⟩ := end_
    exact ⟨last,tail ++ extra,rfl,marker⟩

def InProgress (types : TypeNames) (file : Option String) (rows : List Row) (d : Declaration) (pending : List Row := []) :=
  ∃ pre head body first, rows = pre ++ head :: body ∧ Names.Started types (headerAt file head) first ∧
    Unfinished body ∧ (first.words.head? = some "frame" → Earlier pending (head :: body)) ∧ d = addRows first file body

def Region (types : TypeNames) (file : Option String) (rows : List Row) (d : Declaration) :=
  ∃ pre head body rest first, rows = pre ++ head :: (body ++ rest) ∧
    Names.Started types (headerAt file head) first ∧ Unfinished body ∧ Boundary first (head::body) rest ∧
    d = types.coreBody (addRows first file body)

theorem Region.append (h : Region types file rows d) (extra : List Row) : Region types file (rows ++ extra) d := by
  obtain ⟨pre,head,body,rest,first,rfl,start,span,en,done⟩ := h
  exact ⟨pre,head,body,rest++extra,first,by simp,start,span,en.append extra,done⟩

theorem InProgress.first (h : Names.Started types (headerAt file r) d) : InProgress types file (seen ++ [r]) d [r] := by
  refine ⟨seen,r,[],d,rfl,h,by simp [Unfinished],fun _ => ⟨[],rfl,by simp⟩,?_⟩
  change d = {d with body := #[]}
  rw [←h.empty]

theorem Unfinished.admit (old : Unfinished body) (more : written r ≠ ["end"]) : Unfinished (body ++ [r]) := by
  intro x at_
  rcases List.mem_append.mp at_ with old_ | last
  · exact old _ old_
  · rwa [List.mem_singleton.mp last]

theorem InProgress.blank (h : InProgress types file seen d) (empty : written r = []) :
    InProgress types file (seen ++ [r]) d [r] := by
  obtain ⟨pre,head,body,first,rfl,start,span,prior,rfl⟩ := h
  exact ⟨pre,head,body++[r],first,by simp,start,span.admit (by simp [empty]),
    fun k => (prior k).extend r,by simp [addRows,retained,empty]⟩

theorem InProgress.extended (h : InProgress types file seen d) (full : written r ≠ []) (within : written r ≠ ["end"]) :
    InProgress types file (seen ++ [r]) (File.extended d (lineAt file r)) [r] := by
  obtain ⟨pre,head,body,first,rfl,start,span,prior,rfl⟩ := h
  exact ⟨pre,head,body++[r],first,by simp,start,span.admit within,
    fun k => (prior k).extend r,by simp [addRows,retained,full,File.extended]⟩

theorem InProgress.closed (h : InProgress types file seen d) (nonframe : d.words.head? ≠ some "frame")
    (close : written r = ["end"]) : Region types file (seen ++ [r]) (types.coreBody d) := by
  obtain ⟨pre,head,body,first,rfl,start,span,_,rfl⟩ := h
  change first.words.head? ≠ some "frame" at nonframe
  refine ⟨pre,head,body,[r],first,by simp,start,span,?_,rfl⟩
  rw [Boundary,if_neg nonframe]
  exact ⟨r,[],rfl,close⟩

theorem InProgress.continued (h : InProgress types file seen d [r])
    (more : ¬(d.words.head? = some "frame" ∧ Blocks.frameEnd r)) : InProgress types file seen d := by
  obtain ⟨pre,head,body,first,rfl,start,span,prior,rfl⟩ := h
  refine ⟨pre,head,body,first,rfl,start,span,?_,rfl⟩
  intro k
  exact (prior k).open_ (Bool.eq_false_iff.mpr fun end_ => more ⟨k,end_⟩)

theorem InProgress.frame (h : InProgress types file seen d [r]) (kind : FrameBlock d)
    (last : Blocks.frameEnd r) : Region types file seen d := by
  obtain ⟨pre,head,body,first,rfl,start,span,prior,rfl⟩ := h
  change FrameBlock first at kind
  refine ⟨pre,head,body,[],first,by simp,start,span,?_,?_⟩
  · rw [Boundary,if_pos kind.head]
    exact ⟨r,prior kind.head,last⟩
  · rw [start.layout kind]
    exact (Names.without_procedure _ rfl).symm

private structure History (types : TypeNames) (file : Option String) (seen : List Row) (s : Blocks.State)
    (pending : List Row := []) : Prop where
  current : ∀ d, s.current = some d → NamedBlock d →
    InProgress types file seen d pending
  complete : ∀ d ∈ s.result.declarations.toList, NamedBlock d → Region types file seen d

private theorem History.add (h : History types file seen s) (auth : Authored text r)
    (next : s.add types (Blocks.instruction s.current file r) = .ok t) : History types file (seen ++ [r]) t [r] := by
  have old (d) (mem : d ∈ s.result.declarations.toList) (p : NamedBlock d) := (h.complete d mem p).append [r]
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
      split at next
      · simp [Line.problem,bind,Except.bind] at next
      rename_i nonframe
      simp only [pure_bind] at next
      obtain ⟨_,done,end_⟩ := Vive.Core.Result.bind_ok next
      cases end_
      refine ⟨by simp,?_⟩
      intro d present isProc
      rcases finish_named done present isProc with prior | rfl
      · exact old d prior isProc
      · have p := (Names.named types active).mp isProc
        exact (h.current _ cur p).closed nonframe ((words.named p).trans marker)
    · rename_i within
      cases next
      refine ⟨?_,old⟩
      intro d owner isProc
      cases Option.some.inj owner
      have proc : NamedBlock active := isProc
      have written_ := words.named proc
      subst ws
      exact (h.current _ cur proc).extended blank within

private theorem History.dedent (h : History types file seen s [r]) :
    History types file seen (s.dedent r) := by
  unfold Blocks.State.dedent
  split
  · rename_i d cur
    simp only [Bool.and_eq_true,beq_iff_eq]
    split
    · rename_i done
      refine ⟨by simp,?_⟩
      intro x mem kind
      simp only [Blocks.State.publish,Array.push,List.concat_eq_append,List.mem_append,List.mem_singleton] at mem
      rcases mem with old | rfl
      · exact h.complete _ old kind
      · have active := h.current _ cur kind
        rcases kind with proc | frame
        · simp [ProcedureBlock,done.1] at proc
        · exact active.frame frame done.2
    · rename_i more
      refine ⟨?_,h.complete⟩
      intro x hit kind
      cases Option.some.inj (cur.symm.trans hit)
      exact (h.current _ cur kind).continued more
  · rename_i clear
    exact ⟨by simp [clear],h.complete⟩

private theorem History.step (h : History types file seen s) (auth : Authored text r)
    (next : s.read types file r = .ok t) : History types file (seen ++ [r]) t := by
  obtain ⟨b,put,rfl⟩ := ((readRow_iff s).mp next).2
  exact (h.add auth put).dedent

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

