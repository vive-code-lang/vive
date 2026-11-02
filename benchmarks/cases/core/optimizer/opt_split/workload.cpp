#include "opt_driver.hpp"
#include <algorithm>
namespace bench {
using opt::Word;
using Split = bool (*)(Word, Word, Word *);
static Word oracle(Word n, Word stop) {
    Word out = stop <= n;
    for (Word i=0; i<n; ++i) {
        const Word x = i < stop ? i * UINT64_C(1315423911) : 0;
        out = (out * 33 + (x >> 8)) * 33 + (x & 255);
    }
    return out;
}
Sample exercise(void *symbol, const Settings &s) {
    auto fn = reinterpret_cast<Split>(symbol);
    std::array<Word, 8> stops{};
    for (std::size_t i=0; i<stops.size(); ++i) {
        stops[i] = s.shape == "short" ? 257 + i : 256 - ((s.seed + i) % 8);
        Word out = 0;
        require(fn(256, stops[i], &out) && out == oracle(256, stops[i]), "split prefix or refusal digest");
    }
    Word out = 0;
    require(fn(0,0,&out) && out==1, "empty split");
    return measure(s,[&](Word i){ Word result; require(fn(256,stops[i%8],&result),"split refused"); return result; });
}
} // namespace bench
