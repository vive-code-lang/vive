#include "mutation.hpp"
extern "C" bool vive_mutation(Word n, Word a, Word b, Word c, Word d, Word nested, Word *out) {
    if (n == UINT64_MAX) return slice_clock_elapsed(a, out);
    auto data = make_words(n, 5, 11);
    rotation_meter(1);
    auto parent = std::span(data).subspan(nested ? 1 : 0, nested ? n-2 : n);
    bool fit = a <= b && b <= parent.size() && c <= d && d <= parent.size() && (b <= c || d <= a);
    if (fit) {
        auto left = parent.subspan(a, b-a), right = parent.subspan(c, d-c);
        std::reverse(left.begin(), left.end());
        std::reverse(right.begin(), right.end());
    }
    rotation_meter(0);
    *out = drain(data, fit ? 2 : 0);
    return true;
}
