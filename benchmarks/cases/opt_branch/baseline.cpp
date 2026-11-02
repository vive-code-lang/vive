#include "view.hpp"
extern "C" bool cpp_opt_branch(std::uint64_t l,std::uint64_t r,std::uint64_t bypass,std::uint64_t *out) {
    if (!opt::valid(out,8)) return false;
    *out=l ^ (UINT64_C(7) | (std::uint64_t(bypass || l>=r)<<63)); return true;
}
