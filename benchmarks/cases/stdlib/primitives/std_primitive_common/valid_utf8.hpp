#pragma once
#include <cstddef>
#include <cstdint>
#include <unicode/utf8.h>

inline bool valid_utf8(const std::uint8_t *p, std::size_t n) {
    for (std::size_t i = 0; i < n;) {
        UChar32 scalar;
        U8_NEXT(p, i, n, scalar);
        if (scalar < 0) return false;
    }
    return true;
}
