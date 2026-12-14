-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
namespace Storage491

/-- Core supplies one word. Surface may split a dotted operation into
    several tokens. Only the selected instruction changes spelling. -/
def spelling (op token : String) : String :=
  if op != token then
    if op == "slice.eq_words" && token == "eq_words" then "equal" else token
  else match op with
    | "alloc" => "owner.new"
    | "grow" | "load" | "store" => "owner." ++ op
    | "slice.eq_words" => "slice.equal"
    | _ => token

end Storage491
