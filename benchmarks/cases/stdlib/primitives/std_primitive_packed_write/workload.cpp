#include "bench.hpp"
#include <vector>

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using Byte = std::uint8_t; using Word = std::uint64_t;
    using Roundtrip = bool (*)(const Byte *,std::size_t,Byte *,std::size_t,Word,Word,Word,Word *);
    auto roundtrip = reinterpret_cast<Roundtrip>(symbol);
    Word n = settings.shape == "short" ? 9 : 256;
    Word start = settings.shape == "aligned" ? 0 : 3, dst = settings.shape == "aligned" ? 0 : 5;
    std::vector<Byte> input(n+8), output(n+8,0xa5), expected = output;
    for (Word i = 0; i < input.size(); ++i) input[i] = i*31+settings.seed;
    std::copy_n(input.begin()+start,n,expected.begin()+dst);
    Word answer = 0;
    auto call = [&](Word capacity) { return roundtrip(input.data(),input.size(),output.data(),capacity,
                                                      start,n,dst,&answer); };
    require(call(output.size()) && output == expected && answer == n, "packed write bytes and count");
    require(!call(n+dst-1) && expected == output, "short packed write changed bytes");
    return measure(settings,[&](Word i) { call(output.size()); return answer+output[dst+i%n]; });
}
