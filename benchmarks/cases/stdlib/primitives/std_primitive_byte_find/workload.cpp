#include "bench.hpp"
#include <array>

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using Byte = std::uint8_t; using Word = std::uint64_t;
    using Find = bool (*)(const Byte *,std::size_t,Word,Word,Word *);
    auto find = reinterpret_cast<Find>(symbol);
    constexpr std::size_t n = 512;
    std::array<Byte,n+8> input{};
    const auto pad = settings.seed&7;
    Byte *data = input.data()+pad;
    for (unsigned i = 0; i < n; ++i) data[i] = (i*37+settings.seed)&127;
    const unsigned hit = settings.shape == "early" ? 9 : settings.shape == "late" ? n-2 : n;
    if (hit < n) data[hit] = 0xff;
    Word answer = 0;
    for (Word start : {Word{0},Word{7},Word{10},Word{n}}) {
        require(find(data,n,start,255,&answer) && answer == (start <= hit ? hit : n), "borrowed byte find");
    }
    return measure(settings,[&](Word i) { find(data,n,i&7,255,&answer); return answer; });
}
