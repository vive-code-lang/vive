-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Named

namespace Vive.Surface.Frame.FamilyFragment

def invokes (row : ExpandedRow) := !row.origin.role.isOperand && FamilyDirective.invokes row.text.toSubstring

namespace Invocation

structure Tail where
  text : String := ""
  roles : LocalKey := {}
  sites : List ArgumentSite := []

/-- The last token ends before any trailing line comment. -/
def endColumn (words : Array Token) := (words.back?.map (·.endColumn)).getD 1

def Tail.append (a : Tail) (path : String) (r : ExpandedRow) (text : String) (ts : Array Token) : Tail :=
  let roles := ts.foldl (fun roles (t : Token) =>
    DeclarationFamily.tokenOrigin path roles r.origin t (a.text.length+t.column)) a.roles
  let site : ArgumentSite := ⟨a.text.length+1,r.origin.number,r.origin.changes⟩
  ⟨a.text ++ " " ++ text,roles,site::a.sites⟩

/-- Stop at the first lexical error so a later row cannot close a broken quote. -/
def following (path : String) (rows : List ExpandedRow) (depth : Nat) (args : Tail := {}) : Tail :=
  match rows with
  | [] => args
  | row :: rest =>
    if depth == 0 || row.origin.role.isHead then args else
    match lex "" row.text row.origin.number with
    | .error _ => args.append path row row.text #[]
    | .ok ts =>
      let words := ts.pop
      let next := words.foldl (fun d (t : Token) => Logical.Rows.depthAfter t.text d) depth
      following path rest next (args.append path row (row.text.take (endColumn words-1)) words)

/-- Keep the keyword at its original site. Only tokens inside this replacement
    consult the additional scope and physical rows. -/
def replaceTail (r : ExpandedRow) (keep : Nat) (tail : Tail) :=
  let before := r.text.take keep
  let width := r.text.length-before.length
  let scope := r.origin.fragment.getD {source:=r.text,keys:={}}
  let start := r.origin.column (before.length+1)-1
  let key := sourceSlice scope.source start width scope.positions
  let args : ArgumentRows := ⟨{scope with keys:=scope.keys.insert key tail.roles},key,r.origin.changes.length,tail.sites⟩
  (ExpandedRow.mk before {r.origin with role := .joined args}).replace width tail.text

def joined (r : ExpandedRow) (more : Tail) :=
  if more.sites.isEmpty then r else
    let ts := (lex "" r.text r.origin.number).toOption.getD #[]
    replaceTail r (endColumn ts.pop-1) more

def consumed (r : ExpandedRow) :=
  (ExpandedRow.mk "" r.origin).replace r.text.length ""

/-- Keep ordinals stable for hidden rows and caller blocks. -/
def gather (path : String) (mask : Nat → Bool) (rows : List ExpandedRow) (skip : Nat) (out : Array ExpandedRow) : Array ExpandedRow :=
  match rows with
  | [] => out
  | row :: rest =>
    if skip != 0 && !row.origin.role.isHead then gather path mask rest (skip-1) (out.push (consumed row))
    else if invokes row && !mask (out.size+1) then
      let more := following path rest (Source.Rows.nesting row.text.toSubstring 0)
      gather path mask rest more.sites.length (out.push (joined row more))
    else gather path mask rest 0 (out.push row)

def grouped (path : String) (rows : List ExpandedRow) (mask : Nat → Bool) :=
  if rows.any fun r => invokes r && Source.Rows.nesting r.text.toSubstring 0 != 0 then
    (gather path mask rows 0 #[]).toList
  else rows

end Invocation
end Vive.Surface.Frame.FamilyFragment
