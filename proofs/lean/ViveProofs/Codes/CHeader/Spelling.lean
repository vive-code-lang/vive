-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.CHeader.Block

namespace ViveProofs.Codes.CHeader

def Spelling (a : Argument) (token : List Char) :=
  match a with
  | .bytes bs => ∃ tail, token = '"' :: tail ∧ Quoted tail bs []
  | _ => Scalar a token

private theorem Quoted.split (q : Quoted src bytes rest) :
    ∃ value, src = value ++ rest ∧ Quoted value bytes [] := by
  induction q with
  | endMark => exact ⟨['"'],rfl,.endMark⟩
  | plain ascii tail ih =>
    obtain ⟨value,rfl,more⟩ := ih
    exact ⟨_ :: value,rfl,.plain ascii more⟩
  | escaped byte tail ih =>
    obtain ⟨value,rfl,more⟩ := ih
    exact ⟨_ :: _ :: _ :: _ :: value,rfl,.escaped byte more⟩

private theorem Token.split (h : Token a src rest) :
    ∃ token, src = token ++ rest ∧ Spelling a token := by
  unfold Token at h
  split at h
  · obtain ⟨bs,rfl,more⟩ := h.split
    exact ⟨'"' :: bs,rfl,bs,rfl,more⟩
  · obtain ⟨ok,rfl⟩ := h
    refine ⟨src.takeWhile interior,(List.takeWhile_append_dropWhile ..).symm,?_⟩
    cases a <;> first | exact ok | contradiction

inductive Spelled : List Argument → List (List Char) → Prop
  | done : Spelled [] []
  | word (value : Spelling a s) (tail : Spelled args ts) : Spelled (a::args) (s::ts)

theorem Spelled.get {i : Nat} (h : Spelled args ts) (arg : args[i]? = some v) :
    ∃ t, ts[i]? = some t ∧ Spelling v t := by
  induction h generalizing i with
  | done => contradiction
  | word value tail ih =>
    cases i with
    | zero => cases Option.some.inj arg; exact ⟨_,rfl,value⟩
    | succ i => exact ih arg

def parameters : List (List Char) → List Char
  | [] => []
  | t::ts => t ++ (if ts.isEmpty then [')'] else [',',' ']) ++ parameters ts

private theorem Arguments.words (h : Arguments args src rest) :
    ∃ ts, Spelled args ts ∧ src = parameters ts ++ rest := by
  induction h with
  | done => exact ⟨[],.done,rfl⟩
  | @more x src xs after rest first _ ih =>
    obtain ⟨val,initial,ok⟩ := first.split
    obtain ⟨ts,spell,body⟩ := ih
    have same : xs.isEmpty = ts.isEmpty := by cases spell <;> rfl
    refine ⟨_,.word ok spell,?_⟩
    rw [initial,body,parameters,separator,same]
    simp [List.append_assoc]

/-- Recover each argument token from its actual position in the complete
    physical line, including quoting, commas and the optional continuation. -/
theorem Invocation.tokens (h : Invocation param row line next) :
    ∃ ts, line.toList = intro param ++ parameters ts ++ trailer next ∧ Spelled row.arguments ts := by
  obtain ⟨_,first,body⟩ := h
  obtain ⟨ts,spell,shape⟩ := body.words
  exact ⟨ts,by rw [first,shape,List.append_assoc],spell⟩

end ViveProofs.Codes.CHeader
