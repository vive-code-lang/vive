// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#pragma STDC FENV_ACCESS ON
#include <cstdint>
#include <cstring>

using Word = std::uint64_t;
static bool admitted(Word bits, Word width) {
    if (!width || width > 64) return false;
    const Word magnitude = bits & (UINT64_MAX >> 1);
    const bool negative = bits >> 63;
    Word bound = (width + 1022) << 52;
    if (negative && width < 53) bound += Word{1} << (53 - width);
    return negative && width >= 53 ? magnitude <= bound : magnitude < bound;
}
static Word integer(Word bits) {
    double value;
    std::memcpy(&value, &bits, sizeof(value));
    return static_cast<Word>(static_cast<std::int64_t>(value));
}
extern "C" bool cpp_ff_avexpr_bitwise(Word lhs, Word rhs, Word width, Word use_or, Word *result) {
    if (!result || !admitted(lhs, width) || !admitted(rhs, width)) return false;
    const auto left = integer(lhs), right = integer(rhs);
    *result = use_or ? left | right : left & right;
    return true;
}
