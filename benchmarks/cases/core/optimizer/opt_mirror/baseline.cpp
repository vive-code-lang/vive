#include <cstdint>
#include <cstddef>
#include <vector>
extern "C" bool opt_apply(uint64_t *a,size_t n,uint64_t *out) {
    if (!n || a[0] > n) return false;
    std::vector<uint64_t> scratch(a[0]); uint64_t value=0;
    for (size_t i=1;i<a[0];++i) {scratch[i]=a[i]; a[i]=a[i]+scratch[i]+value; value=value*33 ^ a[i];}
    *out=value; return true;
}
