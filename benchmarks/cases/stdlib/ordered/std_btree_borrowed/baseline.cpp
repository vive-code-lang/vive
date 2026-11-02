#include <map>
#include <set>
template<class K, class V> using LookupMap = std::map<K, V>;
template<class K> using LookupSet = std::set<K>;
#include "control_body.inc"

extern "C" bool cpp_std_btree_borrowed(std::uint64_t n, std::uint64_t scenario, std::uint64_t *result) {
    const auto mode = scenario >> 1;
    return (scenario & 1) == 0 ? run_borrowed_map(n, mode, result)
                               : run_borrowed_set(n, mode, result);
}
