// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "views.hpp"

extern "C" bool cpp_format_vp9_picture(const std::uint8_t *bytes, std::size_t size,
                                        std::uint64_t *profile, std::uint64_t *key) {
    if (!format::admit(format::read(bytes, size), format::out(profile), format::out(key)) ||
        size == 0 || size > 268435391) return false;
    const unsigned first = bytes[0];
    const unsigned value = ((first >> 5) & 1u) | ((first >> 3) & 2u);
    if (value == 3 && (first & 8u)) return false;
    *profile = value;
    *key = !(first & (value == 3 ? 6u : 12u));
    return true;
}
