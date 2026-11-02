#pragma once
#include <cstdint>
extern "C" bool slice_clock_begin(std::uint64_t), slice_clock_end(std::uint64_t);
extern "C" bool slice_clock_elapsed(std::uint64_t, std::uint64_t *);

extern "C" bool vive_resident_query(std::uint64_t n, std::uint64_t mode, std::uint64_t *result) {
    if (n == UINT64_MAX) return slice_clock_elapsed(mode, result);
    auto *state = state_make(n, mode);
    slice_clock_begin(0);
    bool ok = state_query(state, mode, result);
    slice_clock_end(0);
    state_drop(state);
    return ok;
}
