#include "view.hpp"
#include "cast.cpp"
extern "C" bool cpp_opt_ebml(uint64_t x,uint64_t *out) {
    return opt::valid(out,8) && vive_entry(x,out);
}
