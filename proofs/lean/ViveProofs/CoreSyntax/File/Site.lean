-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Procedure

/-! The authored interval of a procedure. The body consists of all
    nonempty tokenized rows after its header and before the first
    standalone end marker. Blank lines and comments keep their source
    positions while contributing no instruction. -/
namespace ViveProofs.CoreSyntax.File
open Vive.Source
open Rows (Row)

def retained (file : Option String) (rows : List Row) :=
  rows.filterMap fun r => if written r = [] then none else some (lineAt file r)

structure Interval (file : Option String) (head : Row) (body : List Row) (d : Declaration) : Prop where
  opening : d.header = lineAt file head
  declared : ∃ p, d.procedure = some p ∧ Header.Declared (written head) p
  noEnd : ∀ r ∈ body, written r ≠ ["end"]
  instructions : d.body.toList = retained file body

def Pending (file : Option String) (seen : List Row) (d : Declaration) :=
  ∃ pre head body, seen = pre ++ head :: body ∧ Interval file head body d

def Site (file : Option String) (rows : List Row) (d : Declaration) :=
  ∃ pre head body last rest, rows = pre ++ head :: (body ++ last :: rest) ∧
    Interval file head body d ∧ written last = ["end"]

theorem Pending.first (h : Declared (lineAt file r) d) : Pending file (seen ++ [r]) d := by
  obtain ⟨p,rfl,parsed⟩ := h
  exact ⟨seen,r,[],rfl,rfl,⟨p,rfl,parsed⟩,by simp,rfl⟩

private theorem more_body {row : Row} (parts : ∀ r ∈ body, written r ≠ ["end"]) (last : written row ≠ ["end"]) :
    ∀ r ∈ body ++ [row], written r ≠ ["end"] := by
  intro r m
  rcases List.mem_append.mp m with m | m
  · exact parts r m
  · rwa [List.mem_singleton.mp m]

theorem Pending.blank (h : Pending file seen d) (empty : written r = []) : Pending file (seen ++ [r]) d := by
  obtain ⟨pre,head,body,rfl,opening,declared,noEnd,words⟩ := h
  exact ⟨pre,head,body++[r],by simp,opening,declared,more_body noEnd (by simp [empty]),by simpa [retained,empty] using words⟩

theorem Pending.extended (h : Pending file seen d) (full : written r ≠ []) (within : written r ≠ ["end"]) :
    Pending file (seen ++ [r]) (File.extended d (lineAt file r)) := by
  obtain ⟨pre,head,body,rfl,opening,declared,noEnd,words⟩ := h
  refine ⟨pre,head,body++[r],by simp,opening,declared,?_,?_⟩
  · exact more_body noEnd within
  · simp [File.extended,retained,words,full]

theorem Pending.closed (h : Pending file seen d) (close : written r = ["end"]) : Site file (seen ++ [r]) d := by
  obtain ⟨pre,head,body,rfl,i⟩ := h
  exact ⟨pre,head,body,r,[],by simp,i,close⟩

theorem Site.append (h : Site file rows d) (extra : List Row) : Site file (rows ++ extra) d := by
  obtain ⟨pre,head,body,last,rest,rfl,i,marker⟩ := h
  exact ⟨pre,head,body,last,rest++extra,by simp,i,marker⟩

private structure Origins (file : Option String) (seen : List Row) (s : Draft) : Prop where
  current : ∀ d, s.owner = some d → ProcedureBlock d → Pending file seen d
  complete : ∀ d, d ∈ s.module_.declarations.toList → ProcedureBlock d → Site file seen d

private theorem Origins.step (orig : Origins file seen s) (next : Transition file r s t) : Origins file (seen ++ [r]) t := by
  have old (d) (mem : d ∈ s.module_.declarations.toList) (p : ProcedureBlock d) := (orig.complete d mem p).append [r]
  obtain ⟨ws,words,put⟩ := next
  unfold Put at put
  change (if ws = [] then _ else _) at put
  by_cases blank : ws = []
  · rw [if_pos blank] at put
    subst t
    refine ⟨?_,old⟩
    intro d owner p
    rw [owner] at words
    exact (orig.current d owner p).blank ((words.body p).trans blank)
  rw [if_neg blank] at put
  cases cur : s.owner with
  | none =>
    rw [cur] at words put
    rw [←words.start] at put
    change Open (lineAt file r) s t at put
    exact ⟨fun d hit p => Pending.first (put.owner cur hit p),fun d mem p => old d (put.members mem p) p⟩
  | some active =>
    rw [cur] at words put
    change (if ws = ["end"] then _ else _) at put
    split at put
    · rename_i marker
      obtain ⟨m,done,rfl⟩ := put
      refine ⟨by simp [Draft.close],?_⟩
      intro d present isProc
      rcases finish_members done present isProc with prior | rfl
      · exact old d prior isProc
      · exact (orig.current _ cur isProc).closed ((words.body isProc).trans marker)
    · rename_i within
      subst t
      refine ⟨?_,old⟩
      intro d owner isProc
      cases Option.some.inj owner
      have eq := words.body (extended_isProc.mp isProc)
      subst ws
      exact (orig.current _ cur isProc).extended blank within

private theorem Origins.read (h : Origins file seen s) (run : Read (Transition file) rows s t) :
    Origins file (seen ++ rows) t := by
  induction run generalizing seen with
  | done => simpa
  | more step _ ih =>
    simpa using ih (h.step step)

theorem procedure_site (format : standalone text) (read : Vive.Source.parse text file = .ok m)
    (member : d ∈ m.declarations.toList) (proc : ProcedureBlock d) :
    ∃ rows stop, Document text rows stop ∧ Site file rows d := by
  obtain ⟨rows,stop,doc,group⟩ := (parse_iff format).mp read
  have none_ : Origins file [] (Draft.close {file}) := ⟨by simp [Draft.close],by simp [Draft.close]⟩
  exact ⟨rows,stop,doc,(none_.read group).complete d member proc⟩

end ViveProofs.CoreSyntax.File
