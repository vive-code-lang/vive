#include "controls.cpp"

extern "C" bool cpp_std_btree_into(std::uint64_t n, std::uint64_t scenario, std::uint64_t *result) {
    const auto mode = scenario >> 1;
    return (scenario & 1) == 0 ? run_map_into(n, mode, result)
                               : run_set_into(n, mode, result);
}
