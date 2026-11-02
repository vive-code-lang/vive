// Use the same C++ span comparisons with the original short and mismatched patterns.
#define state_make regular_make
#include "historical.cpp"
#undef state_make

extern "C" Fixture *state_make(Word n, Word shape) {
    Fixture *state = regular_make(n, 2);
    constexpr Word lengths[] = {0, 0, 1, 7, 8, 9, 32};
    Word length = shape < 7 ? std::min(n, lengths[shape]) : n / 2;
    state->pattern.resize(std::min<std::size_t>(state->pattern.size(), length));
    for (Word i = state->pattern.size(); i < length; ++i)
        state->pattern.push_back(make_cell(key(i)));

    Word mismatch = shape == 7 ? 0 : shape == 8 ? 7 : shape == 9 ? 8 : shape == 10 ? length / 2 : length;
    if (mismatch < length) {
#if OWNER
        state->pattern[mismatch].data[0] ^= 1024;
        state->pattern[mismatch].data[1] ^= 1024;
#else
        state->pattern[mismatch] ^= 1024;
#endif
    }
    return state;
}
