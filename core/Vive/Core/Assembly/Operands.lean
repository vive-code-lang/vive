-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

/-! GNU named operands use %[name] or a single-letter register
    modifier such as %w[name]. A doubled percent sign is literal. -/
namespace Vive.Core.Assembly

mutual
  def operands? : List Char → Option (List String)
    | [] => some []
    | '%' :: '%' :: rest => operands? rest
    | '%' :: '[' :: rest => name? rest []
    | '%' :: c :: '[' :: rest =>
      if c.isAlpha then name? rest [] else operands? (c :: '[' :: rest)
    | _ :: rest => operands? rest

  def name? : List Char → List Char → Option (List String)
    | [], _ => none
    | ']' :: rest, acc => do return String.mk acc.reverse :: (← operands? rest)
    | c :: rest, acc => name? rest (c :: acc)
end

end Vive.Core.Assembly
