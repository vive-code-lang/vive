// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#pragma once
#include "byte_abi.hpp"
#include <array>

namespace span_abi {
using Word = std::uint64_t;
struct Range { const void *data; std::size_t bytes; };

inline bool word_range(const Word *data, std::size_t count, Range &range) {
    if (count > SIZE_MAX / sizeof(Word) ||
        (count && reinterpret_cast<std::uintptr_t>(data) % alignof(Word))) return false;
    range = {data, count * sizeof(Word)};
    return true;
}

template <std::size_t R, std::size_t W>
bool admits(const std::array<Range,R> &readers, const std::array<Range,W> &writers) {
    for (const auto &r : readers) if (!byte_abi::valid(r.data,r.bytes)) return false;
    for (std::size_t i=0; i<W; ++i) {
        const auto &w=writers[i];
        if (!byte_abi::valid(w.data,w.bytes)) return false;
        for (const auto &r : readers) if (!byte_abi::disjoint(r.data,r.bytes,w.data,w.bytes)) return false;
        for (std::size_t j=0; j<i; ++j)
            if (!byte_abi::disjoint(writers[j].data,writers[j].bytes,w.data,w.bytes)) return false;
    }
    return true;
}
}
