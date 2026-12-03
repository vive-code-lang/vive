# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
# The clock observes the decoded value and keeps its cursor private.
proc read_unary in src:bytes val pos:word maximum:word value?:word ok = value err =
  call bits_unary_bounded src pos maximum value ?
  return ok
end
