#include "bench.hpp"
#include <array>

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using Byte = std::uint8_t; using Word = std::uint64_t;
    using Alias = bool (*)(const Byte *,std::size_t,Byte *,std::size_t,Word *);
    auto alias = reinterpret_cast<Alias>(symbol);
    std::array<Byte,32> src{}; std::array<Byte,4> dst{1,2,3,4};
    for (unsigned i = 0; i < src.size(); ++i) src[i] = i*37+settings.seed;
    Word answer = 0;
    auto call = [&](Word i) { return alias(src.data()+i,16,dst.data(),dst.size(),&answer); };
    for (Word i = 0; i < 16; ++i) {
        Word expected = 515*Word(src[i])+src[i+1]+40+dst[2];
        require(call(i) && answer == expected && dst == std::array<Byte,4>{3,2,3,4},
                "forwarded descriptor contents");
    }
    return measure(settings,[&](Word i) { call(i&15); return answer; });
}
