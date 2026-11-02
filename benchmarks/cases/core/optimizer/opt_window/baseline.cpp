#include <cstdint>
#include <cstddef>
#include <vector>
#include <numeric>
extern "C" bool cpp_opt_window(uint64_t n,uint64_t side,uint64_t last,uint64_t *out) {
    if (!out || last>=n) return false;
    std::vector<uint64_t> words(n);std::iota(words.begin(),words.end(),uint64_t(9));
    size_t first=0,count=n; uint64_t total=0;
    while(count>1) {auto half=count/2; total+=words[first+half]; if (!side) first+=half; count-=half;}
    *out=total+words[last]; return true;
}
