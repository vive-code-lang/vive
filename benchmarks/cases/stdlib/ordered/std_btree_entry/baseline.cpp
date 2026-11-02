#include "controls.cpp"

extern "C" bool cpp_std_btree_entry(std::uint64_t n, std::uint64_t scenario, std::uint64_t *result) {
    const auto mode = scenario >> 1;
    return (scenario & 1) == 0 ? run_entry_hits(n, mode, result)
                               : run_entry_misses(n, mode, result);
}
