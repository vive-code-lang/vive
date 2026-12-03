-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Iteration.Encoding
import ViveProofs.CoreSyntax.Physical.Tables.Offsets.Items

/-! The first endpoint is zero. Each subsequent endpoint is the
    cumulative decoded length through its corresponding source
    row, retaining that row's file, column and line number. -/
namespace ViveProofs.CoreSyntax.Physical.Tables.Offsets
open Vive.Source (Line Declaration)
open Vive.Source.TableOffsets (point build)
open Vive.Compiler.Correspondence.Iteration (endpoints)

def marks (base : Nat) : List Line → List (List UInt64) → List Line
  | l::ls, xs::more =>
    let pos := base + xs.length
    point l pos :: marks pos ls more
  | _,_ => []

def rows (d : Declaration) (xs : List (List UInt64)) := point d.header 0 :: marks 0 d.body.toList xs

private theorem through (h : Decoding w lines xs) (n : Nat) (arr : Array Line) :
    lines.foldlM (Vive.Source.TableOffsets.append (spelling w)) (n,arr) =
      .ok (n+xs.flatten.length, (arr.toList ++ marks n lines xs).toArray) := by
  induction h generalizing n arr with
  | nil => simp [marks,pure,Except.pure]
  | cons first _ ih =>
    rw [List.foldlM_cons,next first]
    simp [bind,Except.bind,ih,marks,Nat.add_assoc]

theorem built (h : Decoding w d.body.toList xs) : build (spelling w) d = .ok (rows d xs).toArray := by
  simp [build,←Array.foldlM_toList,through h,rows,pure,Except.pure,bind,Except.bind]

def site (ln : Line) := (ln.number,ln.column,ln.file)

theorem origin (h : Decoding w lines xs) (n : Nat) :
    (marks n lines xs).map site = lines.map site := by
  induction h generalizing n with
  | nil => rfl
  | cons _ _ ih => simp [marks,ih,site,point]

theorem positions (h : Decoding w d.body.toList xs) :
    (rows d xs).map site = (d.header :: d.body.toList).map site := by
  simp [rows,origin h,site,point]

private theorem cumulative (h : Decoding w lines xs) (n : Nat) (first : Line) :
    ((point first n)::marks n lines xs).map Line.words = (endpoints n xs).map (fun i => [toString i]) := by
  induction h generalizing n first with
  | nil => rfl
  | cons hd tl ih =>
    simp only [marks,endpoints,List.map_cons]
    exact congrArg ([toString n] :: ·) (ih _ _)

theorem rendered (h : Decoding w d.body.toList xs) :
    (rows d xs).map Line.words = (endpoints 0 xs).map (fun i => [toString i]) := cumulative h _ _

end ViveProofs.CoreSyntax.Physical.Tables.Offsets
