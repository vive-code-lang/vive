#pragma once
#include <array>
#include <cstddef>
#include <cstdint>
#include <cstring>

namespace format {
using Byte = std::uint8_t;
using Word = std::uint64_t;

struct View {
    std::uintptr_t address;
    std::size_t size;
    bool writable;
};
inline View read(const void *p, std::size_t n) { return {reinterpret_cast<std::uintptr_t>(p), n, false}; }
inline View write(void *p, std::size_t n) { return {reinterpret_cast<std::uintptr_t>(p), n, true}; }
inline View out(Word *p) { return write(p, sizeof(*p)); }

template<class... Args>
inline bool admit(Args... args) {
    const std::array<View, sizeof...(Args)> views{args...};
    for (std::size_t i = 0; i < views.size(); ++i) {
        const auto &a = views[i];
        if (a.size == 0) continue;
        if (a.address == 0 || a.size - 1 > UINTPTR_MAX - a.address) return false;
        for (std::size_t j = 0; j < i; ++j) {
            const auto &b = views[j];
            if (b.size && (a.writable || b.writable) &&
                a.address <= b.address + (b.size - 1) && b.address <= a.address + (a.size - 1))
                return false;
        }
    }
    return true;
}
}
