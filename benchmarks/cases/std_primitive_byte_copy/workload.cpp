#include "bench.hpp"
#include <vector>

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using Byte = std::uint8_t; using Word = std::uint64_t;
    using Copy = bool (*)(const Byte *, std::size_t, Byte *, std::size_t, Word *);
    auto copy = reinterpret_cast<Copy>(symbol);
    const auto n = std::stoul(std::string(settings.shape.substr(5)));
    std::vector<Byte> input(n+8), ring(n+8,0xa5), output(n+8,0xa5);
    for (std::size_t i = 0; i < input.size(); ++i) input[i] = i*17+(i>>4)+settings.seed;
    Word count = 0;
    auto call = [&](Word i) {
        auto s = i&7, d = (3*i+1)&7, e = (5*i+3)&7;
        return copy(input.data()+s,n,ring.data()+d,n,&count) && count == n &&
               copy(ring.data()+d,n,output.data()+e,n,&count) && count == n;
    };
    for (Word i = 0; i < 8; ++i) {
        auto s = i&7, d = (3*i+1)&7, e = (5*i+3)&7;
        require(call(i) && std::equal(input.begin()+s,input.begin()+s+n,ring.begin()+d) &&
                std::equal(input.begin()+s,input.begin()+s+n,output.begin()+e), "FIFO copy bytes");
    }
    auto saved = ring;
    require(!copy(input.data(),n,ring.data(),n-1,&count) && saved == ring, "short copy changed destination");
    require(!copy(ring.data(),n,ring.data()+1,n,&count) && saved == ring, "aliasing copy accepted");
    return measure(settings, [&](Word i) {
        call(i); auto e = (5*i+3)&7; return count+output[e]+output[e+n/2]+output[e+n-1];
    });
}
