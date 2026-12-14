#include <cstdint>
extern "C" bool slice_clock_begin(std::uint64_t), slice_clock_end(std::uint64_t);
extern "C" bool slice_clock_elapsed(std::uint64_t, std::uint64_t *);

#define TIMED_RANGES
#include "cost.cpp"
