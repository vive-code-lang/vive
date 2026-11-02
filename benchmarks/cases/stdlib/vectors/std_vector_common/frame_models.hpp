#pragma once
#include "frame.hpp"
#include <numeric>

namespace vector_bench {
inline Frame extend(Word n, Word capacity, Word first, Word end) {
    if (n > capacity || first > end || end > n) return {std::vector<Word>(n), 0, false};
    Frame frame{{}, n + end - first};
    for (Word i = 0; i < n; ++i) frame.words.push_back(i);
    for (Word i = first; i < end; ++i) frame.words.push_back(i);
    return frame;
}

inline Frame resize(Word n, Word capacity, Word pivot, Word target, Word stop, Word method) {
    if (capacity == UINT64_MAX) return {std::vector<Word>(n), 0, false};
    Frame frame{std::vector<Word>(target), 0};
    const Word prefix = std::min(n, target);
    std::iota(frame.words.begin(), frame.words.begin() + prefix, Word{0});
    const Word added = target - prefix;
    for (Word i = 0; i < added; ++i) frame.words[prefix + i] = method ? 50001 + i : 60000;
    frame.result = (target << 32) | ((method ? added : 0) << 3) | 1;
    return frame;
}

inline Frame clone_range(Word n, Word m, Word first, Word end, Word halt, Word mode) {
    const bool matches = first <= end && end <= n && end - first == m;
    const Word visits = matches ? std::min(m, halt) : 0;
    const Word edge = !matches ? 13 : (visits < m ? 17 : 11);
    Frame frame{{edge, visits}, edge};
    for (Word i = 0; i < n; ++i)
        frame.words.push_back(i >= first && i - first < visits ? 1000 + i - first : 2000 + i);
    for (Word i = 0; i < m; ++i) frame.words.push_back(1000 + i);
    return frame;
}
} // namespace vector_bench
