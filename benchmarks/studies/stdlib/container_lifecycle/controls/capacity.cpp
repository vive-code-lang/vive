#include "items.hpp"

// The original word control also supplies the reserve, clear and refill loop.
extern "C" bool hash_bench_mark(std::uint64_t) { return true; }
#include "capacity_region.cpp"

extern "C" bool run_map_owner(std::uint64_t n, std::uint64_t mode, std::uint64_t *out) {
    using Policy = lifecycle::Map<lifecycle::Owners>;
    *out = run<Policy::Table>(n, mode, Policy::put);
    return true;
}
extern "C" bool run_set_owner(std::uint64_t n, std::uint64_t mode, std::uint64_t *out) {
    using Policy = lifecycle::Set<lifecycle::Owners>;
    *out = run<Policy::Table>(n, mode, Policy::put);
    return true;
}
