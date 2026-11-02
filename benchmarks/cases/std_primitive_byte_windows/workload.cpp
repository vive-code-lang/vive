#include "bench.hpp"
#include <vector>

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using Byte = std::uint8_t; using Word = std::uint64_t;
    using Swap = bool (*)(Byte *, std::size_t, Word, Word *);
    auto swap = reinterpret_cast<Swap>(symbol);
    const auto n = std::stoul(std::string(settings.shape.substr(5)));
    std::vector<Byte> input(2*n+1);
    for (std::size_t i = 0; i < input.size(); ++i) input[i] = (i*17+(i>>4)+settings.seed);
    const auto original = input;
    Word count = 0;
    require(!swap(input.data(),2*n-1,n,&count) && original == input, "short split changed bytes");
    auto call = [&] { return swap(input.data(),2*n,n,&count); };
    require(call() && count == n && input.back() == original.back() &&
            std::equal(original.begin(),original.begin()+n,input.begin()+n) &&
            std::equal(original.begin()+n,original.begin()+2*n,input.begin()), "adjacent split swap");
    return measure(settings,[&](Word i) { call(); return count+input[i%(2*n)]; });
}
