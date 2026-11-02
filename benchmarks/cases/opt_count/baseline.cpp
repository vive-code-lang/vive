#include "view.hpp"
extern "C" bool cpp_opt_count(std::uint64_t x,std::uint64_t *hi,std::uint64_t *lo) {
    if (!opt::admitted(hi,8,lo)) return false;
    *hi=x ? __builtin_clzll(x) : 64;
    *lo=x ? __builtin_ctzll(x) : 64;
    return true;
}
