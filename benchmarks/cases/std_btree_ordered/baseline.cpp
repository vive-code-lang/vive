#include "controls.cpp"

extern "C" bool cpp_std_btree_ordered(std::uint64_t n, std::uint64_t scenario, std::uint64_t *result) {
    const auto mode = scenario >> 1;
    return (scenario & 1) == 0 ? run_ordered_map(n, mode, result)
                               : run_ordered_set(n, mode, result);
}
