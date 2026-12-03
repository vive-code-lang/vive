-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Conditional.Boundary
import ViveProofs.Parser.Layout.Sites

/-! Both branches publish to the enclosing destination. A tuple
    destination removes the outer pair of parentheses from a
    parenthesized branch. All generated delimiters use the site
    of the initial token. -/
namespace ViveProofs.Parser.Layout.Conditional
open Vive.Surface
open Vive.Surface.Frame.Logical.Conditional (values arm arms boundary)

def Tuple (dest body : Array Token) :=
  "," ∈ dest.toList.map Token.text ∧ (body[0]?.map Token.text) = some "(" ∧ (body.back?.map Token.text) = some ")"

instance : Decidable (Tuple dest body) := by unfold Tuple; infer_instance

def contents (dest body : Array Token) :=
  if Tuple dest body then (body.extract 1 (body.size-1)).toList else body.toList

private theorem grouped {dest body : Array Token} :
    (dest.any (·.text == ",") && body[0]?.any (·.text == "(") && body.back?.any (·.text == ")") ) ↔ Tuple dest body := by
  unfold Tuple
  rw [←Array.any_toList]
  simp only [Bool.and_eq_true,List.any_eq_true,beq_iff_eq,List.mem_map,and_assoc]
  cases body[0]? <;> cases body.back? <;> simp

private theorem values_eq : (values dest body).toList = contents dest body := by
  unfold values contents
  simp only [grouped]
  split <;> rfl

def branch (site : Site) (dest body : Array Token) :=
  site.token "{" :: (dest.toList ++ contents dest body ++ [site.token ";",site.token "}"])

private theorem arm_eq : (arm site dest body).toList = branch site dest body := by
  simp [arm,branch,values_eq]

def Split (ts : Array Token) (yes no : Nat) :=
  First ts ["then"] 1 yes ∧ First ts ["else"] 1 no ∧ yes < no ∧ no+1 < ts.size

def printed (ts dest : Array Token) (yes no : Nat) :=
  let site := ts[0]!.toSite
  (ts.extract 0 yes).toList ++ branch site dest (ts.extract (yes+1) no) ++
    site.token "else" :: branch site dest (ts.extract (no+1) ts.size)

def Arms (ts dest out : Array Token) := ∃ yes no, Split ts yes no ∧ out.toList = printed ts dest yes no

theorem arms_iff : arms path ts dest = .ok out ↔ Arms ts dest out := by
  unfold arms Arms Split
  simp only [←boundary_some]
  cases y : boundary ts ["then"] with
  | none => simp [failAt]
  | some yes =>
    cases n : boundary ts ["else"] with
    | none => simp [failAt]
    | some no =>
      simp only [Option.some.injEq,and_assoc,exists_and_left,exists_eq_left']
      by_cases valid : yes < no ∧ no+1 < ts.size
      · simp [valid,bind,Except.bind,pure,Except.pure,printed]
        rw [←Array.toList_inj]
        simp only [Array.toList_append,arm_eq]
        simp [arm_eq,eq_comm,valid.1,valid.2]
      · simp [valid,failAt,bind,Except.bind]; omega

private theorem contents_sites (source : Sites p body.toList) : Sites p (contents dest body) := by
  unfold contents
  split
  · exact source.extract _ _
  · exact source

private theorem branch_sites (mark : p site) (left : Sites p dest.toList) (right : Sites p body.toList) :
    Sites p (branch site dest body) := by
  simp [branch,mark,left,contents_sites right]

theorem Arms.sites (h : Arms ts dest out) (base : Sites p ts.toList) (targets : Sites p dest.toList) : Sites p out.toList := by
  obtain ⟨yes,no,split,eq⟩ := h
  have before := split.1.2.1
  have mark := base.item (i:=0) (by omega)
  rw [eq]
  simp only [printed,Sites.append,Sites.cons,Sites.stamp]
  exact ⟨⟨base.extract _ _,branch_sites mark targets (base.extract _ _)⟩,
    mark,branch_sites mark targets (base.extract _ _)⟩

end ViveProofs.Parser.Layout.Conditional
