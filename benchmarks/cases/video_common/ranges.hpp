// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#pragma once
#include <cstddef>
#include <cstdint>
#include <array>
namespace video {
using byte = std::uint8_t;
using word = std::uint64_t;
struct Span {
    std::uintptr_t first, last;
    bool writable, valid;
    Span(const void *ptr, std::size_t size, bool write)
        : first(size ? reinterpret_cast<std::uintptr_t>(ptr) : UINTPTR_MAX),
          last(size ? first + size - 1 : 0), writable(write), valid(!size || (ptr && first <= last)) {}
};
template<class... More>
bool admitted(Span first, More... more) {
    const std::array<Span, 1 + sizeof...(More)> spans{first, more...};
    for (std::size_t i = 0; i < spans.size(); ++i) {
        const auto &a = spans[i];
        if (!a.valid) return false;
        for (std::size_t j = 0; j < i; ++j) {
            const auto &b = spans[j];
            if ((a.writable || b.writable) && a.first <= b.last && b.first <= a.last) return false;
        }
    }
    return true;
}
inline Span read(const void *p, std::size_t n) { return {p, n, false}; }
inline Span write(void *p, std::size_t n) { return {p, n, true}; }
inline Span result(word *p) { return write(p, sizeof *p); }
}
