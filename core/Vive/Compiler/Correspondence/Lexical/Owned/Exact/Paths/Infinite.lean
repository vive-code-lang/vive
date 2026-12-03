-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Paths.Search
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Paths.Walk

/-!
# May-divergence of a lexical invocation

An infinite path may continue with successive replies or descend
through calls that remain pending. After a finite prefix, divergence
may occur during the search for a lexical action or inside an
opaque supplier whose contract includes divergence. A supplier can
also block by admitting no further transition.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact.Paths
open Core Reference Marked

open Vive.Analysis (Infinite)

abbrev Unbounded (σ : Type) := String → Slots → Memory → σ → Prop

def Outside (p : Program) (busy : Unbounded σ) (a : Focus σ) :=
  ∃ name xs, a.next p (.request (.procedure name) xs) ∧ p.definition name = none ∧ busy name xs a.mem a.host

def Enters (p : Program) (supply : Supply σ) (busy : Unbounded σ) (a : Focus σ) :=
  ∃ events b, Walk (Move p supply) a events b ∧ (Searching p b ∨ Outside p busy b)

def Diverges (p : Program) (supply : Supply σ) (busy : Unbounded σ) (a : Focus σ) :=
  Infinite (fun s t => ∃ label, Move p supply s label t) a ∨ Enters p supply busy a

theorem Diverges.more (h : Diverges p supply busy a) :
    (Searching p a ∨ Outside p busy a) ∨ ∃ event b, Move p supply a event b ∧ Diverges p supply busy b := by
  rcases h with path | ⟨_,_,path,fin⟩
  · obtain ⟨b,⟨event,one⟩,later⟩ := path.tail
    exact .inr ⟨event,b,one,.inl later⟩
  · cases path with
    | here => exact .inl fin
    | cons step tail => exact .inr ⟨_,_,step,.inr ⟨_,_,tail,fin⟩⟩

theorem Diverges.coinduct {live : Focus σ → Prop} (start : live a)
    (progress : ∀ b, live b → (Searching p b ∨ Outside p busy b) ∨ ∃ event c, Move p supply b event c ∧ live c) :
    Diverges p supply busy a := by
  by_cases reached : Enters p supply busy a
  · exact .inr reached
  left
  let active := fun b => live b ∧ ¬ Enters p supply busy b
  apply Infinite.coinduct (live := active) ⟨start,reached⟩
  rintro b ⟨possible,never⟩
  rcases progress b possible with here | ⟨event,c,step,later⟩
  · exact (never ⟨[],b,.here,here⟩).elim
  · refine ⟨c,⟨event,step⟩,later,?_⟩
    rintro ⟨_,_,path,out⟩
    exact never ⟨_,_,.cons step path,out⟩

end Vive.Compiler.Correspondence.Lexical.Owned.Exact.Paths
