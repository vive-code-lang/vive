// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "span_admission.hpp"
#include <algorithm>

namespace {
using namespace span_abi;
enum class Search { lower, upper, binary };
template<Search kind>
bool find(const Word *words, std::size_t n, Word key, Word *out) {
    Range data;
    if (!word_range(words,n,data) || !admits(std::array{data},std::array{Range{out,sizeof *out}})) return false;
    if (!n) {
        if constexpr (kind == Search::binary) return false;
        *out=0;
        return true;
    }
    const Word *pos;
    if constexpr (kind == Search::upper) pos = std::upper_bound(words,words+n,key);
    else pos = std::lower_bound(words,words+n,key);
    if constexpr (kind == Search::binary) if (pos == words+n || *pos != key) return false;
    *out = pos-words;
    return true;
}
}
extern "C" bool cpp_span_lower(const Word *p, std::size_t n, Word key, Word *out) { return find<Search::lower>(p,n,key,out); }
extern "C" bool cpp_span_upper(const Word *p, std::size_t n, Word key, Word *out) { return find<Search::upper>(p,n,key,out); }
extern "C" bool cpp_span_binary(const Word *p, std::size_t n, Word key, Word *out) { return find<Search::binary>(p,n,key,out); }
